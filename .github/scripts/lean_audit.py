#!/usr/bin/env python3
"""Lean audit runner for GitHub Actions.

Reads one target per line from AUDIT_TARGETS:
    owner/repo@commit-or-ref[#project-subdir][!post-build-command]
Shallow-clones each target at a pinned commit into RUNNER_TEMP, runs
`lake exe cache get` and `lake build`, scans Lean sources for sorry/admit and
axiom declarations, optionally runs a post-build command, and writes a log, a
small JSON result and a Markdown summary. It never clones into the caller's
project directory.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

OUT = Path(os.environ.get("AUDIT_OUT", "audit-out"))
TARGETS_RAW = os.environ.get("AUDIT_TARGETS", "")
BUILD_TIMEOUT = int(os.environ.get("AUDIT_BUILD_TIMEOUT", "2400") or "2400")
CACHE_TIMEOUT = int(os.environ.get("AUDIT_CACHE_TIMEOUT", "600") or "600")
POST_TIMEOUT = int(os.environ.get("AUDIT_POST_TIMEOUT", "3600") or "3600")
CLONE_TIMEOUT = int(os.environ.get("AUDIT_CLONE_TIMEOUT", "1800") or "1800")

TARGET_RE = re.compile(r"^(?P<repo>[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)@(?P<ref>[^#!\s]+)(?:#(?P<subdir>[^!\s]+))?$")
SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")


def log(message: str) -> None:
    print(message, flush=True)


def parse_targets(text: str) -> list[dict[str, str]]:
    targets: list[dict[str, str]] = []
    for number, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        head, bang, post = line.partition("!")
        match = TARGET_RE.match(head.strip())
        if not match:
            raise ValueError(f"line {number}: expected owner/repo@commit[#subdir][!command], got {line!r}")
        targets.append({
            "repo": match.group("repo"),
            "ref": match.group("ref"),
            "subdir": (match.group("subdir") or "").strip("/"),
            "post_command": post.strip() if bang else "",
            "line": line,
        })
    if not targets:
        raise ValueError("AUDIT_TARGETS contains no targets")
    return targets


def run_command(command: list[str], cwd: Path, timeout: int, env: dict[str, str] | None = None) -> tuple[int, str]:
    """Run a command in its own process group and kill the whole group on timeout."""
    proc = subprocess.Popen(
        command,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
        start_new_session=True,
    )
    try:
        output, _ = proc.communicate(timeout=timeout)
        return proc.returncode, output or ""
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            output, _ = proc.communicate(timeout=15)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            output, _ = proc.communicate()
        return 124, (output or "") + f"\n[audit] timed out after {timeout} s\n"


def resolve_commit(repo: str, ref: str, workdir: Path) -> str:
    """Resolve a branch, tag or short SHA to a full commit SHA without cloning."""
    if re.fullmatch(r"[0-9a-fA-F]{40}", ref):
        return ref.lower()
    if SHA_RE.fullmatch(ref):
        # A short SHA is not a ref, so ask the GitHub commits API for the full SHA.
        api_url = f"https://api.github.com/repos/{repo}/commits/{ref}"
        headers = {
            "Accept": "application/vnd.github.sha",
            "User-Agent": "lean-audit",
            "X-GitHub-Api-Version": "2022-11-28",
        }
        token = os.environ.get("GITHUB_TOKEN")
        if token:
            headers["Authorization"] = f"Bearer {token}"
        try:
            request = urllib.request.Request(api_url, headers=headers)
            with urllib.request.urlopen(request, timeout=60) as response:
                sha = response.read().decode("utf-8").strip().lower()
            if re.fullmatch(r"[0-9a-f]{40}", sha):
                return sha
            raise RuntimeError(f"GitHub API returned invalid SHA {sha!r}")
        except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError) as exc:
            raise RuntimeError(f"could not resolve {repo}@{ref} through the GitHub API: {exc}") from exc
    url = f"https://github.com/{repo}.git"
    code, out = run_command(["git", "ls-remote", url], workdir, timeout=120)
    if code != 0:
        raise RuntimeError(f"git ls-remote failed for {repo}: {out[-500:]}")
    for line in out.splitlines():
        parts = line.split()
        if len(parts) != 2:
            continue
        sha, name = parts
        if name in (ref, f"refs/heads/{ref}", f"refs/tags/{ref}"):
            return sha
    raise RuntimeError(f"ref {ref!r} not found in {repo} as a branch or tag")


def checkout(repo: str, commit: str, dest: Path) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    run_git(["git", "init", "-q"], dest)
    run_git(["git", "remote", "add", "origin", f"https://github.com/{repo}.git"], dest)
    code, out = run_command(
        ["git", "fetch", "--depth", "1", "--no-tags", "origin", commit],
        cwd=dest, timeout=CLONE_TIMEOUT,
    )
    if code != 0:
        raise RuntimeError(f"git fetch {commit} failed: {out[-800:]}")
    code, out = run_command(["git", "checkout", "-q", "FETCH_HEAD"], cwd=dest, timeout=120)
    if code != 0:
        raise RuntimeError(f"git checkout failed: {out[-800:]}")
    code, out = run_command(["git", "rev-parse", "HEAD"], cwd=dest, timeout=30)
    if code != 0 or out.strip().lower() != commit.lower():
        raise RuntimeError(f"HEAD mismatch: expected {commit}, got {out.strip()}")


def run_git(args: list[str], cwd: Path) -> None:
    code, out = run_command(args, cwd=cwd, timeout=120)
    if code != 0:
        raise RuntimeError(f"{' '.join(args)} failed: {out[-500:]}")


def find_project_dir(repo_dir: Path, subdir: str) -> Path | None:
    candidates: list[Path] = []
    if subdir:
        candidate = repo_dir / subdir
        if (candidate / "lakefile.toml").is_file() or (candidate / "lakefile.lean").is_file():
            return candidate
        return None
    if (repo_dir / "lakefile.toml").is_file() or (repo_dir / "lakefile.lean").is_file():
        return repo_dir
    for name in ("lakefile.toml", "lakefile.lean"):
        for path in sorted(repo_dir.rglob(name)):
            if ".lake" in path.parts or ".git" in path.parts:
                continue
            candidates.append(path.parent)
    if not candidates:
        return None
    candidates.sort(key=lambda p: (len(p.relative_to(repo_dir).parts), str(p)))
    return candidates[0]


def strip_lean_comments(text: str) -> str:
    """Remove Lean line comments and nested block comments, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


SORRY_RE = re.compile(r"\bsorry\b")
ADMIT_RE = re.compile(r"\badmit\b")
AXIOM_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)[ \t]+)*"
    r"axiom[ \t]+"
)
SORRY_AX_RE = re.compile(r"\bsorryAx\b")


def scan_sources(root: Path) -> dict[str, int]:
    lean_files = 0
    lean_lines = 0
    sorry_count = 0
    admit_count = 0
    axiom_count = 0
    sorry_ax_count = 0
    skipped_parts = {".git", ".lake", "lake-packages", "build"}
    for path in sorted(root.rglob("*.lean")):
        if any(part in skipped_parts for part in path.relative_to(root).parts):
            continue
        try:
            raw = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        lean_files += 1
        lean_lines += raw.count("\n") + (0 if raw.endswith("\n") or not raw else 1)
        clean = strip_lean_comments(raw)
        sorry_count += len(SORRY_RE.findall(clean))
        admit_count += len(ADMIT_RE.findall(clean))
        axiom_count += len(AXIOM_RE.findall(clean))
        sorry_ax_count += len(SORRY_AX_RE.findall(clean))
    return {
        "lean_files": lean_files,
        "lean_lines": lean_lines,
        "sorry_count": sorry_count,
        "admit_count": admit_count,
        "axiom_decl_count": axiom_count,
        "sorry_ax_mentions": sorry_ax_count,
    }


def safe_name(repo: str) -> str:
    return repo.replace("/", "__")


def audit_one(target: dict[str, str], clone_root: Path, logs_dir: Path) -> dict[str, Any]:
    repo = target["repo"]
    ref = target["ref"]
    subdir = target["subdir"]
    record: dict[str, Any] = {
        "repo": repo,
        "requested_ref": ref,
        "requested_subdir": subdir,
        "commit": None,
        "project_subdir": None,
        "build_command": "lake build",
        "build_result": "not_started",
        "build_exit_code": None,
        "build_seconds": None,
        "post_command": target.get("post_command") or None,
        "post_result": "not_requested" if not target.get("post_command") else "not_started",
        "post_exit_code": None,
        "post_seconds": None,
        "cache_get_result": "not_started",
        "lean_files": None,
        "lean_lines": None,
        "sorry_count": None,
        "admit_count": None,
        "axiom_decl_count": None,
        "sorry_ax_mentions": None,
        "log_file": f"logs/{safe_name(repo)}.log",
        "notes": [],
    }
    log_path = OUT / record["log_file"]
    start = time.time()

    def write_log(text: str) -> None:
        with log_path.open("a", encoding="utf-8") as handle:
            handle.write(text)
            if not text.endswith("\n"):
                handle.write("\n")

    try:
        commit = resolve_commit(repo, ref, clone_root)
        record["commit"] = commit
        write_log(f"=== {repo}@{commit} (requested {ref}) ===")
        dest = clone_root / safe_name(repo)
        log(f"[{repo}] fetching {commit}")
        checkout(repo, commit, dest)
        project = find_project_dir(dest, subdir)
        if project is None:
            record["build_result"] = "no_lean_project"
            if record["post_command"]:
                record["post_result"] = "skipped_no_project"
            record["notes"].append(f"no lakefile.toml/lakefile.lean found (subdir={subdir or '.'})")
            write_log(f"[audit] {record['notes'][-1]}")
            record["build_seconds"] = round(time.time() - start, 1)
            return record
        record["project_subdir"] = str(project.relative_to(dest)) if project != dest else "."
        write_log(f"[audit] project dir: {record['project_subdir']}")
        scan = scan_sources(project)
        record.update(scan)
        write_log(
            "[audit] static scan: "
            f"files={scan['lean_files']} lines={scan['lean_lines']} "
            f"sorry={scan['sorry_count']} admit={scan['admit_count']} "
            f"axiom_decl={scan['axiom_decl_count']} sorryAx={scan['sorry_ax_mentions']}"
        )
        env = os.environ.copy()
        env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
        env["ELAN_HOME"] = str(Path.home() / ".elan")
        lake = shutil.which("lake", path=env["PATH"])
        if not lake:
            record["build_result"] = "setup_failed"
            record["notes"].append("lake not found on PATH after elan install")
            write_log(f"[audit] {record['notes'][-1]}")
            record["build_seconds"] = round(time.time() - start, 1)
            return record

        toolchain = project / "lean-toolchain"
        if toolchain.is_file():
            write_log(f"[audit] lean-toolchain: {toolchain.read_text(encoding='utf-8').strip()}")
        manifest = project / "lake-manifest.json"
        cache_code, cache_out = 124, ""
        if manifest.is_file():
            log(f"[{repo}] lake exe cache get (timeout {CACHE_TIMEOUT}s)")
            cache_code, cache_out = run_command([lake, "exe", "cache", "get"], project, CACHE_TIMEOUT, env)
            write_log(f"$ lake exe cache get\n{cache_out}\n[audit] cache get exit={cache_code}")
            record["cache_get_result"] = "success" if cache_code == 0 else ("timeout" if cache_code == 124 else "failed")
        else:
            record["cache_get_result"] = "not_applicable"
            write_log("[audit] no lake-manifest.json; skipped cache get")

        build_start = time.time()
        log(f"[{repo}] lake build (timeout {BUILD_TIMEOUT}s)")
        build_code, build_out = run_command([lake, "build"], project, BUILD_TIMEOUT, env)
        record["build_seconds"] = round(time.time() - build_start, 1)
        write_log(f"$ lake build\n{build_out}\n[audit] lake build exit={build_code} seconds={record['build_seconds']}")
        record["build_exit_code"] = build_code
        if build_code == 0:
            record["build_result"] = "success"
        elif build_code == 124:
            record["build_result"] = "timeout"
        else:
            record["build_result"] = "failed"
        if build_code == 0 and record["post_command"]:
            post_start = time.time()
            log(f"[{repo}] post command: {record['post_command']} (timeout {POST_TIMEOUT}s)")
            post_code, post_out = run_command(["bash", "-lc", record["post_command"]], project, POST_TIMEOUT, env)
            record["post_seconds"] = round(time.time() - post_start, 1)
            record["post_exit_code"] = post_code
            record["post_result"] = "success" if post_code == 0 else ("timeout" if post_code == 124 else "failed")
            write_log(f"$ {record['post_command']}\n{post_out}\n[audit] post command exit={post_code} seconds={record['post_seconds']}")
        elif record["post_command"]:
            record["post_result"] = "skipped_build_failed"
        log(
            f"[{repo}] build_result={record['build_result']} sorry={record['sorry_count']} "
            f"axioms={record['axiom_decl_count']} post_result={record['post_result']}"
        )
    except Exception as exc:  # keep the run alive for the other targets
        record["build_result"] = "clone_or_setup_failed"
        record["notes"].append(str(exc))
        try:
            write_log(f"[audit] ERROR: {exc}")
        except OSError:
            pass
        log(f"[{repo}] ERROR: {exc}")
    finally:
        if record["build_seconds"] is None:
            record["build_seconds"] = round(time.time() - start, 1)
    return record


def markdown_summary(records: list[dict[str, Any]], run_url: str) -> str:
    lines = [
        "# Lean audit results",
        "",
        f"Run: {run_url}",
        "",
        "| Repository | Commit | Build | Exit | Post | sorry | admit | axiom decl | Lean files | Log |",
        "|---|---|---|---:|---|---:|---:|---:|---:|---|",
    ]
    for r in records:
        def show(value: Any) -> str:
            return "n/a" if value is None else str(value)
        commit = (r["commit"] or "-")[:10]
        lines.append(
            f"| {r['repo']} | `{commit}` | {r['build_result']} | {show(r['build_exit_code'])} "
            f"| {r.get('post_result', 'not_requested')} "
            f"| {show(r['sorry_count'])} | {show(r['admit_count'])} | {show(r['axiom_decl_count'])} "
            f"| {show(r['lean_files'])} | `{r['log_file']}` |"
        )
    lines += [
        "",
        "Counts are static, comment-stripped scans of `.lean` files in the Lean project directory.",
        "A build failure means the audit could not confirm compilation; it does not by itself falsify a theorem.",
        "A green build is not peer review and does not show that a proof claim is complete.",
        "",
    ]
    for r in records:
        if r["notes"]:
            lines.append(f"- **{r['repo']}**: " + "; ".join(r["notes"]))
    return "\n".join(lines) + "\n"


def run_url() -> str:
    return (
        f"{os.environ.get('GITHUB_SERVER_URL', 'https://github.com')}/"
        f"{os.environ.get('GITHUB_REPOSITORY', 'beli7393/yang-mills-base')}/actions/runs/"
        f"{os.environ.get('GITHUB_RUN_ID', 'local')}"
    )


def write_outputs(out_dir: Path, records: list[dict[str, Any]]) -> str:
    out_dir.mkdir(parents=True, exist_ok=True)
    url = run_url()
    result = {
        "schema": "lean-audit-v2",
        "generated_at": datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "run_url": url,
        "note": "No proof is claimed complete. A green build or comparator does not make a proof claim true; sorry and axiom counts are static scans.",
        "results": records,
    }
    (out_dir / "results.json").write_text(json.dumps(result, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    summary = markdown_summary(records, url)
    (out_dir / "summary.md").write_text(summary, encoding="utf-8")
    step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if step_summary:
        with open(step_summary, "a", encoding="utf-8") as handle:
            handle.write(summary)
    return summary


def matrix_mode() -> int:
    try:
        targets = parse_targets(TARGETS_RAW)
    except ValueError as exc:
        log(f"error: {exc}")
        return 2
    include = [
        {"index": index, "repo": target["repo"], "line": target["line"]}
        for index, target in enumerate(targets, start=1)
    ]
    print("matrix=" + json.dumps({"include": include}), flush=True)
    return 0


def merge_mode(source_dir: Path, out_dir: Path) -> int:
    records: list[dict[str, Any]] = []
    if source_dir.is_dir():
        for result_path in sorted(source_dir.glob("**/results.json")):
            try:
                data = json.loads(result_path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                log(f"[merge] skipped {result_path}: {exc}")
                continue
            for record in data.get("results", []):
                records.append(record)
            logs_src = result_path.parent / "logs"
            if logs_src.is_dir():
                shutil.copytree(logs_src, out_dir / "logs", dirs_exist_ok=True)
    records.sort(key=lambda r: r.get("repo", ""))
    if not records:
        records = [{
            "repo": "(no results)",
            "requested_ref": "",
            "commit": None,
            "build_result": "no_result_artifact",
            "build_exit_code": None,
            "post_result": "not_requested",
            "sorry_count": None,
            "admit_count": None,
            "axiom_decl_count": None,
            "lean_files": None,
            "log_file": "",
            "notes": ["No per-repository results.json artifact was found."],
        }]
    summary = write_outputs(out_dir, records)
    log(summary)
    return 0


def main() -> int:
    args = sys.argv[1:]
    if args[:1] == ["--matrix"]:
        return matrix_mode()
    if args[:1] == ["--merge"]:
        if len(args) != 3:
            log("usage: lean_audit.py --merge <artifact-dir> <out-dir>")
            return 2
        return merge_mode(Path(args[1]), Path(args[2]))
    try:
        targets = parse_targets(TARGETS_RAW)
    except ValueError as exc:
        log(f"error: {exc}")
        return 2
    logs_dir = OUT / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    clone_root = Path(tempfile.mkdtemp(prefix="lean-audit-", dir=os.environ.get("RUNNER_TEMP") or None))
    records: list[dict[str, Any]] = []
    try:
        for target in targets:
            record = audit_one(target, clone_root, logs_dir)
            records.append(record)
            # Remove the clone at once; the log and JSON keep the evidence.
            shutil.rmtree(clone_root / safe_name(target["repo"]), ignore_errors=True)
    finally:
        shutil.rmtree(clone_root, ignore_errors=True)
    summary = write_outputs(OUT, records)
    log(summary)
    failed = [r for r in records if r["build_result"] not in ("success",)]
    # Do not fail the workflow for a repository build failure; the JSON records it.
    # Exit non-zero only when every target failed before the scan could run.
    if len(failed) == len(records) and all(r["lean_files"] is None for r in records):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
