# Lean and claimed-proof audit

Status date: 2026-12-25. **No proof of the Yang–Mills Existence and Mass Gap
problem is complete.** This report audits the three named Lean repositories
(`lgt`, `OSreconstruction`, `reflection-positivity`) and the seven claimed full
proofs listed in [../sources.md](../sources.md), section J.

## Method and status labels

- Every repository was checked to exist with `curl` against the GitHub API and
  was shallow-cloned one at a time (blobless for the three large repositories),
  then deleted. Recorded commit and date are from the cloned `HEAD`.
- `sorry`, `admit` and `axiom` counts come from a scanner that strips Lean
  block comments (`/- … -/`) and line comments (`--`) first. Counts cover all
  `.lean` files in the clone. Where a count is not exhaustive, the row says so.
- Local builds were moved off the cloud project. The workflow
  [`.github/workflows/lean-audit.yml`](../.github/workflows/lean-audit.yml)
  (script [`.github/scripts/lean_audit.py`](../.github/scripts/lean_audit.py))
  is started with `workflow_dispatch` and a target list of the form
  `owner/repo@commit-or-ref[#project-subdir][!post-build-command]`. A prepare job
  builds a matrix, each target runs in its own job on a fresh GitHub-hosted
  runner inside `RUNNER_TEMP`, and a merge job collects results. Each audit job
  checks out the pinned commit, installs elan, runs `lake exe cache get` and
  `lake build`, scans the Lean sources, deletes the clone, and uploads the full
  log, a small `results.json`, and a Markdown summary as an artifact. An
  optional `!command` runs after a successful build; its exit code and output
  are recorded (used for the OSreconstruction comparator). The workflow does
  not push commits. No Lean repository is cloned into this cloud project.
- Build success/failure for all nine workflow targets comes from run
  [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534)
  and, for the new lemma, run [51709652902](https://github.com/beli7393/yang-mills-base/actions/runs/51709652902).
  Results were read from the job logs and downloaded artifacts (`results.json`,
  `summary.md`, per-repo log). External CI claims are labelled as external and
  are not counted as independent verification.
- **checked**: verified directly in the cloned source, by a recorded local
  command, or by the recorded API result.
- **unchecked**: not built, not exhaustively counted, or comparator/CI result
  not run independently here.
- **unrefereed**: not peer reviewed. The Clay Institute has not accepted any
  of these results.

## Audit table

| Repository / claim | Build result or failure reason | `sorry` / axiom count | What it actually proves | Claim true or false | Check status | First unchecked step |
|---|---|---|---|---|---|---|
| **mrdouglasny/lgt** (`b8793cc`, 2026-07-21) | **Build success** in GitHub Actions run [51700252265](https://github.com/beli7393/yang-mills-base/actions/runs/51700252265) on commit `b8793ccf6a51e00e9e2b1685ba191b8626e37137`: `lake exe cache get` then `lake build` completed with exit 0 (build 01:18:23–01:20:05 UTC, about 1 min 42 s). Artifact `lean-audit-51700252265` holds the log, JSON result and summary. **Confirmed again** in run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on the same commit: `lake build` exit 0 in 120.5 s. | 0 `sorry`, 0 `admit`, 0 `axiom` declarations in 31 `.lean` files; Actions scan `files=31, lines=10,029, sorry=0, admit=0, axiom_decl=0`. | Strong-coupling lattice mass gap for `U(n)` Wilson gauge theory on `(ℤ/Nℤ)^d`, `d ≥ 2`, `N ≥ 3`, `n ≥ 1`, `β < 1/(4n·maxNeighbors d)`: `ym_mass_gap_exponential_decay` and `ym_mass_gap_rate_exists` give algebraic/exponential decay of the connected plaquette two-point function with `m = (−log α)/2 > 0`. Strong coupling only; fixed torus; no continuum limit. | **True as stated in `sources.md`** (the source explicitly says strong coupling only). Not a Clay proof. | Source: **checked**. Build: **checked** in GitHub Actions run `51700252265` (log and artifact read). Peer review: **unrefereed**. | Weak-coupling volume-uniform transfer-matrix gap, then the `a → 0` continuum limit. |
| **xiyin137/OSreconstruction** (`cf0904e`, 2026-11-02) | **Build success** in GitHub Actions runs [51702445165](https://github.com/beli7393/yang-mills-base/actions/runs/51702445165), [51700252265](https://github.com/beli7393/yang-mills-base/actions/runs/51700252265), and again in run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `cf0904e34a7c146a9f312f601e3707dca4a87697`: `lake exe cache get` then `lake build` exit 0 in 2,032.2 s (about 33 min 52 s in the latest run). **Comparator run in `51708564534`:** strict `bash verification/check.sh comparator` **failed with exit 1** because the runner kernel exposes Landlock ABI v8 while landrun requires v9 (`Failed to apply sandbox: failed to apply Landlock restrictions: missing kernel Landlock support. Got Landlock ABI v8, wanted {Landlock V9; FS: all; Net: all; Scoped: all}`). The fallback `bash verification/check.sh comparator --development` (explicitly unsandboxed; log prints `WARNING: THIS IS NOT REAL LANDRUN!`) built `Solution` (9,917 jobs), exported `OSReconstructionAudit.e_to_r`, `OSReconstructionAudit.e_to_r_osii`, `OSReconstructionAudit.r_to_e` with whitelist `propext`, `Quot.sound`, `Classical.choice`, and the Lean default kernel accepted it (`Lean default kernel accepts the solution`, `Your solution is okay!`); combined post command exit 0 in 575.9 s. Artifacts: `lean-audit-job-2` / `lean-audit-job-…` for run `51708564534`, and `lean-audit-51702445165`. | 0 `admit`, 0 project `axiom` declarations; 3 `sorry` tokens occur only in `os-reconstruction/verification/comparator/Challenge.lean`, the comparator's intentional placeholder file excluded from `defaultTargets` (the development comparator log warns on those 3 declarations). Actions scan: 855 Lean files, 348,564 lines, `sorry=3`, `admit=0`, `axiom_decl=0`, `sorryAx` mentions 0. | Distributional Osterwalder–Schrader reconstruction: `os_to_wightman` (`Main.lean:30`) turns `OsterwalderSchraderAxioms d` plus an arity-linear `OSLinearGrowthCondition` into `WightmanFunctions d` with `IsWickRotationPair`; also `os_to_wightman_osii_original`, `wightman_to_os_axioms`, `wightman_to_os`. The axioms and growth condition are **not inhabited** in the package; no Yang–Mills theory is built. | **True as a reconstruction theorem; not a Yang–Mills existence proof.** Comparator: **development mode passes; strict sandboxed mode not run** (Landlock ABI v9 unavailable on the runner). | Source: **checked**. Build: **checked** in GitHub Actions runs `51702445165`, `51700252265`, `51708564534` (logs read). Comparator: **checked in unsandboxed development mode** in run `51708564534`; **unchecked in strict sandboxed mode**. Peer review: **unrefereed**. | Re-run `verification/check.sh comparator` in strict mode on a host with Landlock ABI v9, then produce 4D SU(2) Wilson-lattice Schwinger functions whose weak limit satisfies OS1–OS4 (especially OS3 reflection positivity) and the arity-linear growth condition. |
| **mrdouglasny/reflection-positivity** (`1cf7183`, 2026-07-19) | **Build success** in GitHub Actions run [51702445128](https://github.com/beli7393/yang-mills-base/actions/runs/51702445128) on commit `1cf718319c8f3b6ff3724a1a5781110aa9fc0630`: `lake exe cache get` took about 90 s and `lake build` then exited 0 (01:34:31–01:35:07 UTC, about 36 s). A combined run [51700252265](https://github.com/beli7393/yang-mills-base/actions/runs/51700252265) also exited 0. Artifact `lean-audit-51702445128` holds the full log, JSON result and summary. **Confirmed again** in run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on the same commit: `lake build` exit 0 in 24.9 s. | 0 `sorry`, 0 `admit`, 0 `axiom` declarations in 22 `.lean` files; Actions scan `files=22, lines=4,585, sorry=0, admit=0, axiom_decl=0`. | Abstract OS reflection inner product and reflection Cauchy–Schwarz; physical Hilbert space completion (`ReflectionSystem`); `GappedTransfer` susceptibility bound and connected two-point bound; `TimeTranslatedSystem` transfer operator and `reflectionCorrelation_eq_inner_T_pow`; general kernel-iterate Feynman–Kac dictionary (`partition_eq_trace`, `twoPoint_dictionary`). The transfer gap is supplied at instantiation. **Chessboard estimates and FLS graph theorem are stubs** (`Chessboard/Chessboard.lean`, `Graph/FreedmanLovaszSchrijver.lean` contain planned statements in docstrings only; `formalization.yaml` says so). | **Partly false:** the `sources.md` claim of "chessboard estimates" is not proved (stub). The OS reflection positivity, pre-Hilbert construction, and transfer-matrix gap → variance bound claims are true in the source (build confirmed by Actions). | Source: **checked**. Build: **checked** in GitHub Actions runs `51702445128` and `51700252265` (logs read). Peer review: **unrefereed**. | Implement the chessboard / multiple-reflection estimates, and instantiate the framework for a concrete 4D lattice gauge continuum limit. |
| **umpolungfish/yang-mills-lean4** (`2cf1346`, 2026-12-22) | **Build success** in GitHub Actions run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `2cf13466d9a9a6ca3119ba06ee76298e8ed73488`: `lake exe cache get` then `lake build` exit 0 in 1,514.2 s (about 25 min 14 s). This reproduces the repository's own green CI on the recorded commit. | Actions scan of all 187 `.lean` files (124,906 lines): `sorry=10`, `admit=0`, `axiom_decl=0`. The 10 `sorry` tokens are in Palomar/Judge harness files (`Challenge.lean`, `PalomarChallenge.lean`, `Judge/*`); the `Imscribing/` main library has 0 `sorry`. `native_decide` appears in unrelated `Imscribing/Millennium/AbsoluteShtukaTower.lean`. | The named theorem `Imscribing.YangMills.UnifiedClosure.unified_clay_yang_mills` exists and takes only `2 ≤ N`, conjoining `YangMills.ClayYangMillsMassGap4D`, a certificate `mass_gap = 2 log(52/27)`, and a lattice spectral weld. However, `su_yang_mills_rg_conjecture_unconditional` (`SUClosure.lean:2115–2128`) sets `a_seq m := (fullRank…WilsonSetup …).gaugeSetup.Δ`, i.e. the "lattice spacing" is defined to equal the finite-volume gap, so `Δ_latt / a_seq = 1` tautologically; lattice observables use `iidProbeFamily`. `formalization.yaml` describes an unrelated EtaChoi project. | **False as a 4D Yang–Mills existence/mass-gap proof.** The Lean theorem is syntactically present and the build is green, but the scaling limit is circular and the observables are not the SU(N) Wilson Schwinger functions. | Source: **checked**. Build: **checked** in GitHub Actions run `51708564534` (log read; 0 project axioms in scan). `#print axioms`: **unchecked**. Physics claim: **unrefereed**. | Replace `a_seq := Δ_latt` with an actual lattice spacing tending to 0 and prove convergence of SU(N) Wilson lattice Schwinger functions to a non-Gaussian OS theory with a continuum gap. |
| **anaxia-research/4Y-M** (`3f9d60d`, 2026-12-24) | **Build success** in GitHub Actions run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `3f9d60df2cf92f07a8264351b3f7d82c76ceed0f`: `lake exe cache get` then `lake build` exit 0 in 606.9 s (about 10 min 7 s). This reproduces the repository's own green CI on the recorded commit. | Actions scan of all 107 `.lean` files (23,490 lines): `sorry=0`, `admit=0`, `axiom_decl=0`. `axioms.txt` reports 3,076 theorems using at most `propext`, `Classical.choice`, `Quot.sound`. | Exact-arithmetic box certificate on `2024³ × 1012` for `0 ≤ b ≤ 1/3` (`StarCert.lean`); `YangMills.OneBox.onebox_gap` and `gap_of_pressure` reduce a gap bound to pressure functions `X`; tuning, finite-group algebra, and many conditional polymer estimates. The paper's mass gap is **conditional on pressure bound `(P)`** uniform in the lattice spacing. README line 153 says `D^rest` is not bounded, so the first strip beyond `β = 0.3626` remains open. | **True as stated (conditional, with a box certificate); false as an unconditional Clay proof.** | Source: **checked**. Build: **checked** in GitHub Actions run `51708564534` (log read). Peer review: **unrefereed**. | Prove pressure bound `(P)` / the one-box certificate `X(1012; b) ≤ x*` over the full tuning range (uniform along the continuum tuning), and bound `D^rest` beyond `β = 0.3626`. A first Lean reduction is in [`lean/GapNext/OneBox.lean`](../lean/GapNext/OneBox.lean); see [gaps-next.md](gaps-next.md). |
| **ColinBundschu/mass-gap** (`9a93f32`, 2026-09-25) | **Build success** in GitHub Actions run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `9a93f328885f0c6336bd3552e497f731bf07ec54`, subdir `lean`: `lake build` exit 0 in 1,661.8 s (about 27 min 42 s). `lake exe cache get` failed (this project uses Lean core, not Mathlib), then the build ran from source. | Actions scan of all 289 `.lean` files (493,190 lines): `sorry=0`, `admit=0`, `axiom_decl=0`. Lean core only, no Mathlib dependencies. | Constructive representation theory of SU(N) (Weyl dimension, fusion identities, Casimirs), spectral gap criterion and certified finite Hamiltonian truncations, and an auxiliary one-dimensional chain. README's "Still to Complete": **uniform lattice mass gap** in volume and representation cutoff, and the **weak-coupling continuum limit**. | **False as a full proof.** The repository itself says it is in-progress and the uniform/continuum parts are missing; `sources.md` describes it as "aims at", which is accurate. | Source: **checked**. Build: **checked** in GitHub Actions run `51708564534` (log read). Peer review: **unrefereed**. | Prove a positive lattice mass gap uniform in spatial volume and representation cutoff, then pass to a relativistic continuum theory as the lattice spacing goes to zero. |
| **lluiseriksson/THE-ERIKSSON-PROGRAMME** (`cdf9415`, 2026-12-20) | **Workflow build is vacuous.** Run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `cdf9415ad09d02420a8e8b461dc75d9331437203` ran `lake exe cache get` (success) then `lake build`, which exited 0 in **0.8 s with "Build completed successfully (0 jobs)"** — the root default target compiles nothing, so this does not verify `YangMillsCore`. The repository's own CI job "lake build YangMillsCore + oracle" is recorded `completed / success` on `cdf9415` (external, not reproduced here). | Actions scan of all 4,701 `.lean` files (461,791 lines): `sorry=0`, `admit=0`, **`axiom_decl=14`**, `sorryAx=0`. README claims 4,170 frontier modules with 0 `sorry` and 0 `Classical.choice`; `YangMillsCore` has a recorded green 8,466-job build with oracle readouts clean (`project-state.json`). | Strong-coupling volume-uniform Wilson-loop area law (`normalized_wilson_loop_area_law`, `normalized_exp_wilson_loop_area_law` in `YangMills/L1_GibbsMeasure/RestrictedGate.lean`), strong-coupling lattice reductions, and many certificates. `project-state.json` and `HYPOTHESIS_FRONTIER.md` state that the mass-gap assembly lemmas are sequence lemmas with **no spectral gap**, `hRpoly` is an explicit hypothesis, and the 4D continuum / OS–Wightman reconstruction (M4–M5) is **open / 0%**. | **False as a full proof; the repository says so.** The `sources.md` description is accurate as a large program with an open frontier. | Source/CI: **checked**. Workflow build: **unchecked** (0-job build; no module compiled). Axiom census beyond the count of 14: **unchecked**. Peer review: **unrefereed**. | Build `YangMillsCore` explicitly through the workflow, audit the 14 `axiom` declarations, then prove the uniform remainder estimate `hRpoly`, the 4D continuum limit and OS/Wightman reconstruction. |
| **guihao0728ster/Yang-Mills-Existence-Mass-Gap** (`1906b73`, 2026-04-23) | **Not buildable as Lean:** run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `1906b73b57706a6f02fd5a3a85795222d3a4db32` returned `no_lean_project` (no `lakefile.toml`/`lakefile.lean` at root); 39 files, **0 `.lean` files** (TeX/PDF manuscripts only). No CI runs. | Not applicable: no Lean code. | Six self-published manuscript proofs (TeX/PDF), no machine-checked artifact. | **False as a formal proof.** `sources.md` describes it as "six claimed independent proofs"; there is no formalization to audit. | Existence/wording: **checked**. Proof: **unchecked / unrefereed** (TeX only). | Formally state and check a single proof; the manuscripts' shared claims (for example `β(g) < 0 at all couplings`) are not machine-checked or refereed. |
| **MathePhysics/4D_Wilson_Loop_RG** (`953e7d0`, 2026-12-24) | **Build timeout** in GitHub Actions run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534) on commit `953e7d0249cd85e4584d4e4f3f1fa4f5465a131b`, subdir `LEAN/CoreLean`: `lake exe cache get` succeeded, then `lake build` ran for 3,600.1 s and was killed by the 3,600 s timeout (`exit 124`, `[audit] timed out after 3600 s`). The last logged completed target was `[10744/18774] Built CoreLean.BlockFormErrorNorm`; the full build is **not verified**. No CI runs on the recorded commit. | Actions scan of the `LEAN/CoreLean` project dir: 6,026 `.lean` files, 1,381,947 lines, **`sorry=72`**, `admit=0`, `axiom_decl=0`, `sorryAx` mentions 3. Headline theorem `CoreLean.WilsonLoop.boundAndLimit` **depends on `sorryAx`** (`LEAN/CoreLean/CoreLean/WilsonLoop/Axioms.lean`). `exists_flowData_stoppingEstimates_of_window` ends in `sorry` (README). | Partial/conditional Lean development: Bałaban background field and unit-lattice pieces, angular one-loop coefficient, conditional coupling flow, lattice symmetries and reflection positivity; the full-sequence convergence and bound are conditional on estimates whose construction is open. README says the manuscript proof is LLM-generated and not rigorously verified. | **False as a formal proof.** README itself says the Lean proof is incomplete and depends on `sorryAx`. | Source: **checked**. Build: **timeout, unchecked** (workflow exit 124 after 1 h). Sorry census: **checked** in project dir (6,026 files, 72 `sorry`); full-repo outer paths and `#print axioms`: **unchecked**. Peer review: **unrefereed**. | Build the core target with more time (or narrower target) to confirm compilation; close `exists_flowData_stoppingEstimates_of_window` without `sorryAx` by proving one RG flow and step coefficients satisfy both the stopping-scale and two-cutoff estimates. |
| **hexagonmath.org/2610.00341v3** (preprint v3, 18 Oct 2026) | Preprint only; HTML fetched 2026-12-24. No standalone Lean build here. It links formalization to a `creelie/4Y-M` GitHub path; that link was not built or audited. | Not applicable (paper); linked Lean sorry/axiom counts **unchecked**. | By its abstract: proves uniqueness, clustering and a transfer-matrix gap on the lattice at strong coupling (SU(2) up to `β_W = 0.345`, SU(3) up to `0.76`, every compact simple group when `N|β| < 2κ_G/29`); proves that a one-cube Dobrushin–Shlosman estimate uniform along the continuum tuning **would** give a mass gap for every continuum limit; proves the estimate at strong coupling and obstacles to it; constructs renormalised continuum limits along subsequences and reduces nontriviality to a ratio of lattice two-point functions. The abstract explicitly says it **does not prove** the estimate along the tuning or the continuum limit and **does not solve the Clay problem**. | **True as described in `sources.md` (conditional result); false as a full proof.** | Source: **checked**. Build/formalization: **unchecked**. Peer review: **unrefereed**. | Prove the one-cube estimate uniformly along the continuum tuning (or the lattice two-point ratio bound it depends on). |

## Build notes

- **Local attempts stopped.** Lean `v4.30.0` was tried locally on 2026-12-24. For
  `reflection-positivity`, `lake exe cache get` hit its 150 s local timeout while
  cloning Mathlib, and `lake build` then compiled Mathlib/Aesop from source
  without finishing in the 240 s cap (last logged progress:
  `[418/422] Built Mathlib.Tactic.Simps.Basic`). Those temporary toolchains and
  build trees were deleted. No Lean repository is cloned into this project.
- **GitHub Actions is now the build path.** Workflow `lean-audit.yml`, run
  `51700252265` (targets: the three named repositories, in order), finished
  `completed / success` on 2026-12-25. Job log evidence:
  - `lgt` (`b8793ccf6a51e00e9e2b1685ba191b8626e37137`): cache get 01:16:02–01:18:23 UTC; `lake build` 01:18:23–01:20:05 UTC, exit 0; `sorry=0`, `axioms=0`, 31 files.
  - `OSreconstruction` (`cf0904e34a7c146a9f312f601e3707dca4a87697`): cache get 01:20:27–01:22:03 UTC; `lake build` 01:22:03–01:58:42 UTC, exit 0; `sorry=3`, `axioms=0`, 855 files.
  - `reflection-positivity` (`1cf718319c8f3b6ff3724a1a5781110aa9fc0630`): cache get 01:59:05–02:01:05 UTC; `lake build` 02:01:05–02:01:38 UTC, exit 0; `sorry=0`, `axioms=0`, 22 files.
  - Artifact: `lean-audit-51700252265` (70,951 bytes; 5 files: `results.json`, `summary.md`, and 3 logs).
- Two single-target runs were also started on separate runners while the first
  run was in progress: `51702445128` for `reflection-positivity` (`completed /
  success`; artifact `lean-audit-51702445128`, 3,893 bytes; build 01:34:31–01:35:07 UTC) and `51702445165` for `OSreconstruction` (`completed /
  success`; artifact `lean-audit-51702445165`, 64,836 bytes; build
  01:34:31–01:59:34 UTC). Both confirm the combined-run results.
- Workflow inputs: `targets` (list of
  `owner/repo@commit-or-ref[#subdir][!post-command]`), `build_timeout_seconds`
  (default 3600), `cache_timeout_seconds` (default 600), `post_timeout_seconds`
  (default 3600). A prepare job builds a matrix; each target runs in its own
  job; a merge job writes results sorted by repo into
  `lean-audit-merged-<run_id>`. Clones live under `RUNNER_TEMP`, are deleted
  after each target, and only `audit-out/` is uploaded. The workflow does not
  push commits and does not change this project.
- **Run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534)**
  (2026-12-25, 9 targets, tooling at commit `3f5e1748…`) finished `failure`
  overall because the `guihao0728ster` target has no Lean project and its job
  exits nonzero; the other 8 audit jobs and the merge job concluded `success`.
  Artifacts: per-target `lean-audit-job-<n>` and merged
  `lean-audit-merged-51708564534` (1,093,728 bytes). Per-target evidence:
  - `lgt`: success, 120.5 s; 31 files, 10,029 lines, 0 `sorry`, 0 axioms.
  - `OSreconstruction`: build success, 2,032.2 s; 855 files, 348,564 lines,
    3 `sorry` (placeholders), 0 axioms. Comparator strict mode: exit 1 at
    landrun sandbox (`Landlock ABI v8`, wanted `V9`). Development fallback
    (`--development`, unsandboxed): built `Solution` (9,917 jobs), exported
    `e_to_r`, `e_to_r_osii`, `r_to_e`, kernel accepted (`Your solution is
    okay!`); combined post command exit 0 in 575.9 s.
  - `reflection-positivity`: success, 24.9 s; 22 files, 4,585 lines, 0 `sorry`,
    0 axioms.
  - `umpolungfish/yang-mills-lean4`: success, 1,514.2 s; 187 files, 124,906
    lines, `sorry=10`, 0 axioms; all 10 `sorry` in harness files.
  - `anaxia-research/4Y-M`: success, 606.9 s; 107 files, 23,490 lines, 0
    `sorry`, 0 axioms.
  - `ColinBundschu/mass-gap` (`#lean`): success, 1,661.8 s; 289 files, 493,190
    lines, 0 `sorry`, 0 axioms; `lake exe cache get` failed (Lean core only).
  - `lluiseriksson/THE-ERIKSSON-PROGRAMME`: `lake build` exit 0 in 0.8 s with
    **0 jobs** (no default target compiled); 4,701 files, 461,791 lines,
    `sorry=0`, **`axiom_decl=14`**. Not a verification of `YangMillsCore`.
  - `guihao0728ster/Yang-Mills-Existence-Mass-Gap`: `no_lean_project` (0
    `.lean` files; no lakefile at root).
  - `MathePhysics/4D_Wilson_Loop_RG` (`#LEAN/CoreLean`): cache get success;
    `lake build` timeout after 3,600.1 s (exit 124, incomplete); 6,026 files,
    1,381,947 lines, `sorry=72`, 0 axioms.
- **Lemma run [51709652902](https://github.com/beli7393/yang-mills-base/actions/runs/51709652902)**
  (`beli7393/yang-mills-base@f20cf2d…#lean`): success; `lake build` exit 0 in
  11.6 s (8,477 jobs); artifact `lean-audit-merged-51709652902`; scan: 2 Lean
  files, 0 `sorry`, 0 `admit`, 0 `axiom`. Earlier run `51708564583` failed
  because `betaTop` and `xStar` needed `noncomputable`.
- External CI results listed above for section J repositories are evidence
  about the recorded commits, not independent verification; for Eriksson the
  external CI job builds `YangMillsCore`, which this workflow's 0-job build does
  not reproduce. Two claimed-proof entries (`guihao0728ster/…` and the Hexagon
  preprint) have no evaluated Lean build here.
- A green build only shows that the Lean files compile. A green build does not
  make a proof claim true and is not peer review. No proof claim in this report
  is marked complete.
