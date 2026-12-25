# Audit reports

Status date: 2026-12-25. **No claim of a complete proof of the Clay
Yang–Mills problem is accepted here. The problem is open.**

- [lean-audit.md](lean-audit.md) — audit of the three named Lean
  repositories and the seven claimed full proofs in
  [../sources.md](../sources.md), section J. Each row records existence,
  build result or failure reason, `sorry`/axiom count, what is actually
  proved, whether the claim is true, and the first unchecked step. Labels:
  **checked** (verified in the repository or by a recorded command),
  **unchecked** (not built, not exhaustively counted, or not run), and
  **unrefereed** (not peer reviewed).
- [gaps-next.md](gaps-next.md) — the strongest three pieces, ordered by how
  much of the full proof each unlocks, with exact theorem statements, gaps,
  and the first crisp missing lemma.

## Builds off the cloud project

Lean builds run in GitHub Actions through
[`.github/workflows/lean-audit.yml`](../.github/workflows/lean-audit.yml) with
[`.github/scripts/lean_audit.py`](../.github/scripts/lean_audit.py). A dispatch
takes a list `owner/repo@commit-or-ref[#subdir]`, checks out each pinned commit
on a runner, installs elan, runs `lake exe cache get` and `lake build`, scans
`sorry`/`admit`/`axiom`, and uploads the log plus `results.json` and
`summary.md` as an artifact. No Lean repository is cloned into this project.

The first run on 2026-12-25 (three named repositories, run
[51700252265](https://github.com/beli7393/yang-mills-base/actions/runs/51700252265))
finished `success`; artifacts are `lean-audit-51700252265`,
`lean-audit-51702445128` and `lean-audit-51702445165`. All three named
repositories compiled: `lgt` (31 files, 0 `sorry`, 0 axioms), `OSreconstruction`
(855 files, 3 comparator-placeholder `sorry` tokens, 0 axioms) and
`reflection-positivity` (22 files, 0 `sorry`, 0 axioms). The section J
repositories were not rebuilt here; their rows cite external CI where it exists.

## Headline findings

- `mrdouglasny/lgt`: exists; GitHub Actions `lake build` success (run
  `51700252265`); scan gives 0 `sorry` and 0 `axiom` declarations; proves only
  the strong-coupling lattice mass gap for `U(n)`. Claim in `sources.md` is
  true as stated. Details are in [lean-audit.md](lean-audit.md).
- `xiyin137/OSreconstruction`: exists; GitHub Actions `lake build` success (runs
  `51702445165`, `51700252265`); the 3 `sorry` tokens are intentional
  comparator placeholders in `Challenge.lean`, excluded from the library.
  Proves Euclidean-to-Wightman reconstruction **from OS axioms that the
  package does not construct**.
- `mrdouglasny/reflection-positivity`: exists; GitHub Actions `lake build`
  success (runs `51702445128`, `51700252265`); 0 `sorry`; the chessboard
  estimates claimed in `sources.md` are a stub, not proved.
- Six J-repositories/preprints claim a full proof. None is a complete
  machine-checked 4D continuum proof; the specific defects and first unchecked
  steps are listed in [lean-audit.md](lean-audit.md).
