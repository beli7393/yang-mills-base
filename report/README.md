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
- [uniform-bound-review.md](uniform-bound-review.md) — devil's-advocate review
  of the uniform constant in `OneCubeEstimate` `(D)` (hexagon:2610.00341v3 §X,
  pp. 21–22, 34–41), under 40 lines.
- [forest-gauge.md](forest-gauge.md) — Route A small-lattice test of the
  forest/axial gauge version of `D(n, α)`: the massless `n=2, d=1` model gives
  `K_c = N_2 = 1`, so no fixed `α < 1` holds; actual SU(2) stays open.
- [resampling-gap.md](resampling-gap.md) — field-by-field audit of the
  joint-resampling gap: plan fields are vacuous, `IsWilsonTuning` alone is
  refuted by `blowupTuning`, and the conditional theorem is proved with no
  `sorry`.
- [restricted-model.md](restricted-model.md) — concrete finite restricted
  model (`n = 2`, coupled two-link Gibbs law) where `UniformAverageStep` and
  `OneCubeEstimate` are proved with `α = 2/3`, `ℓ = 2`; SU(2) comparison table;
  not a proof for SU(2).
- [su2-setup.md](su2-setup.md) — finite-volume SU(2) Wilson Gibbs setup on a
  four-dimensional torus with link values in SU(2) (the `Q8` quaternion
  approximation), finite partition function, conditional link kernels, the
  deterministic class-budget step, and the strong-coupling implication; the
  uniform bound for the actual SU(2) measure stays open.
- [su2-strong.md](su2-strong.md) — boundary-only 64-class SU(2) cube datum,
  explicit constants `boundaryD = 32` and class weight `64`, proved orbit
  count for `N ≥ 3`, exact `N = 2` shortfall `139/4`, and strong-coupling
  `DSh` with no orbit-count hypothesis; uniform-in-`k`, weak coupling, and the
  full Haar SU(2) measure stay open.
- [block-influence.md](block-influence.md) — block influence `d_k(x,y)` as
  total-variation change of a block law, named `SU2BlockContraction`
  hypothesis, bridge to `DSh` with `blockAlpha B alpha = (1 + (B − 1) alpha)/B`
  and uniform constant `(1 + alpha)/2`, and the conditional `OneCubeEstimate`
  theorem; `SU2BlockSystem.lean` builds the real block partition and
  conditional kernel, proves the volume-independent row bound `≤ 1/2` and
  `DSh` with constant `3/4` for fixed `β₀ = 1/2048` (no `N` in the condition);
  strong coupling is uniform in volume, and only crossover/weak coupling is
  open research, honest chance about 10 percent.

## Builds off the cloud project

Lean builds run in GitHub Actions through
[`.github/workflows/lean-audit.yml`](../.github/workflows/lean-audit.yml) with
[`.github/scripts/lean_audit.py`](../.github/scripts/lean_audit.py). A dispatch
takes a list `owner/repo@commit-or-ref[#subdir]`, checks out each pinned commit
on a runner, installs elan, runs `lake exe cache get` and `lake build`, scans
`sorry`/`admit`/`axiom`, and uploads the log plus `results.json` and
`summary.md` as an artifact. No Lean repository is cloned into this project.

The workflow now takes `owner/repo@commit-or-ref[#subdir][!post-command]` and
runs one matrix job per target plus a merge job. The first run on 2026-12-25
(three named repositories, run
[51700252265](https://github.com/beli7393/yang-mills-base/actions/runs/51700252265))
finished `success`; artifacts are `lean-audit-51700252265`,
`lean-audit-51702445128` and `lean-audit-51702445165`. All three compiled:
`lgt` (31 files, 0 `sorry`, 0 axioms), `OSreconstruction` (855 files, 3
comparator-placeholder `sorry` tokens, 0 axioms) and `reflection-positivity`
(22 files, 0 `sorry`, 0 axioms).

Run [51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534)
(2026-12-25, nine targets) ran the three named repositories again, the
OSreconstruction comparator, and the six section J Lean repositories. Eight
audit jobs and the merge job concluded `success`; the overall run is `failure`
only because `guihao0728ster/…` has no Lean project. Results read from the
artifacts (`lean-audit-job-<n>`, `lean-audit-merged-51708564534`):

- `lgt`: success (120.5 s), 31 files, 0 `sorry`, 0 axioms.
- `OSreconstruction`: build success (2,032.2 s), 855 files, `sorry=3`
  (comparator placeholders), 0 axioms. Comparator: **strict mode failed with
  exit 1** because the runner kernel has Landlock ABI v8 and comparator landrun
  requires v9; the unsandboxed **`--development` fallback passed** (built
  `Solution`, exported `e_to_r`, `e_to_r_osii`, `r_to_e`, Lean kernel accepted:
  `Your solution is okay!`; exit 0 in 575.9 s).
- `reflection-positivity`: success (24.9 s), 22 files, 0 `sorry`, 0 axioms.
- `umpolungfish/yang-mills-lean4`: success (1,514.2 s), 187 files, `sorry=10`
  (all in harness files), 0 axioms.
- `anaxia-research/4Y-M`: success (606.9 s), 107 files, 0 `sorry`, 0 axioms.
- `ColinBundschu/mass-gap` (`#lean`): success (1,661.8 s), 289 files, 0 `sorry`,
  0 axioms.
- `lluiseriksson/THE-ERIKSSON-PROGRAMME`: `lake build` exit 0 in 0.8 s with
  **0 jobs** (no default target compiled; not a verification of
  `YangMillsCore`); 4,701 files, `sorry=0`, `axiom_decl=14`.
- `guihao0728ster/Yang-Mills-Existence-Mass-Gap`: `no_lean_project` (0 `.lean`
  files).
- `MathePhysics/4D_Wilson_Loop_RG` (`#LEAN/CoreLean`): **build timeout** after
  3,600.1 s (exit 124); 6,026 files, `sorry=72`, 0 axioms.

Lemma run [51709652902](https://github.com/beli7393/yang-mills-base/actions/runs/51709652902)
(`beli7393/yang-mills-base@f20cf2d…#lean`) finished `success`: `lake build`
exit 0 in 11.6 s, 0 `sorry`, 0 `admit`, 0 axioms, 2 Lean files; artifact
`lean-audit-merged-51709652902`. Details in [gaps-next.md](gaps-next.md).

OneCube gate run [51722013871](https://github.com/beli7393/yang-mills-base/actions/runs/51722013871)
(`beli7393/yang-mills-base@0bb4600…#lean`) finished `success`: `lake build`
exit 0 in 10.8 s (8,478 jobs), artifact `lean-audit-merged-51722013871`; scan:
3 Lean files, 360 lines, **`sorry=1`**, `admit=0`, `axiom decl=0`. It adds
`lean/GapNext/OneCube.lean` with the exact paper statement `D(n, α)` from
hexagon:2610.00341v3 §X (Definition 42, Theorems 43/45, §X.G item (D)) and
12 named sub-lemmas: 11 closed, 1 open (`oneCubeEstimate_of_wilson_tuning`,
the uniform estimate along the continuum tuning). The old `OneBox` placeholder
was renamed `OneBoxOneCubeBound`. Details in [gaps-next.md](gaps-next.md).

Uniform-bound review run [51723986045](https://github.com/beli7393/yang-mills-base/actions/runs/51723986045)
(`beli7393/yang-mills-base@1417fc3…#lean`) finished `success`: `lake build`
exit 0 in 13.7 s (8,478 jobs), artifact `lean-audit-merged-51723986045`; scan:
3 Lean files, 388 lines, **`sorry=1`**, `admit=0`, `axiom decl=0`. It adds
[`report/uniform-bound-review.md`](uniform-bound-review.md) (24 lines) and
weakens sub-lemma 12 to the explicit scale constant
`scaleConstant βW n k = alphaStarSU2 (βW k) (n k)`: the single `sorry` is now
at the uniform step `∃ α<1, ℓ>0, ∀ k, A_k ≤ α ∧ n_k a_k ≤ ℓ`. The review finds
that the paper states `(D)` as unproved (p. 34), not hidden in a constant;
forest-gauge, gauge-disorder, single-line and scale risks remain open. Details
in [gaps-next.md](gaps-next.md).

Forest-gauge and resampling-plan run [51726722739](https://github.com/beli7393/yang-mills-base/actions/runs/51726722739)
(`beli7393/yang-mills-base@9ac756e…#lean`) finished `success`: `lake build`
exit 0 in 17.4 s (8,478 jobs), artifact `lean-audit-merged-51726722739`; scan:
4 Lean files, 468 lines, **`sorry=1`**, `admit=0`, `axiom decl=0`. Route A
adds `lean/GapNext/ForestGauge.lean` (toy data `forestToyData`; proofs
`forestToy_fails_DSh` and `forestToy_holds_at_one`) and
[`report/forest-gauge.md`](forest-gauge.md). Route B names
`JointResamplingPlan` and `UniformAverageStep`, proves
`classInfluence_le_budget_sum` and `oneCubeEstimate_of_joint_resampling`, and
leaves one `sorry` in `exists_jointResamplingPlan_of_wilson_tuning`. Earlier
runs `51725686399` and `51726139473` failed at the new toy lemma; `9ac756e`
fixed it. Details in [gaps-next.md](gaps-next.md).

Joint-resampling gap run [51729250910](https://github.com/beli7393/yang-mills-base/actions/runs/51729250910)
(`beli7393/yang-mills-base@602d53b…#lean`) finished `success`: `lake build`
exit 0 in 15.3 s (8,478 jobs), artifact `lean-audit-merged-51729250910`; scan:
4 Lean files, 577 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
[`report/resampling-gap.md`](resampling-gap.md), proves
`canonicalJointResamplingPlan`, `exists_jointResamplingPlan_fields`, and
`oneCubeEstimate_iff_exists_uniformAverageStep`, and refutes the old
`IsWilsonTuning`-only statement with `blowupTuning`: `blowupTuning_isWilson`
holds while `blowupTuning_no_scale_bound`,
`blowupTuning_not_OneCubeEstimate`, and
`blowupTuning_not_exists_uniformAverageStep` hold. `oneCubeEstimate_of_wilson_tuning`
is now conditional on `hU : ∃ P, UniformAverageStep F P` and has no `sorry`.
Earlier runs `51728080070` and `51728626859` failed in the new toy lemmas;
`9daa4f3` and `602d53b` fixed them. Details in [gaps-next.md](gaps-next.md).

Restricted-model run [51732661767](https://github.com/beli7393/yang-mills-base/actions/runs/51732661767)
(`beli7393/yang-mills-base@dc74f4f…#lean`) finished `success`: `lake build`
exit 0 in 16.2 s (8,478 jobs), artifact `lean-audit-merged-51732661767`; scan:
5 Lean files, 731 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
[`report/restricted-model.md`](restricted-model.md) and
`lean/GapNext/RestrictedModel.lean`: fixed `n = 2`, coupled two-link Gibbs law
with weights `(2, 1)`, proved `UniformAverageStep` and `OneCubeEstimate` with
`α = 2/3`, `ℓ = 2`. The `blowupTuning` refutation and conditional theorem stay
unchanged. Earlier restricted-model runs `51730663056`, `51731201503`,
`51731681923`, and `51732168549` failed in proof-script lines of the new
lemma; commits `a1e7a56` through `dc74f4f` fixed them. Details in
[gaps-next.md](gaps-next.md).

SU(2) setup run [51734869156](https://github.com/beli7393/yang-mills-base/actions/runs/51734869156)
(`beli7393/yang-mills-base@429e476…#lean`) finished `success`: `lake build`
exit 0 in 21.2 s, artifact `lean-audit-merged-51734869156`; scan: 6 Lean
files, 1031 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
[`report/su2-setup.md`](su2-setup.md) and
`lean/GapNext/SU2Setup.lean`: finite-volume SU(2) Wilson weight and partition
function, single-link conditional kernels, deterministic budget-to-class-sum
step, and strong-coupling implication. The first SU2 run `51734343475` failed
on proof-script details; `429e476` fixed them. Details in
[gaps-next.md](gaps-next.md).

SU(2) strong-coupling run [51737411459](https://github.com/beli7393/yang-mills-base/actions/runs/51737411459)
(`beli7393/yang-mills-base@a0b7d29…#lean`) finished `success`: `lake build`
exit 0 in 25.5 s, artifact `lean-audit-merged-51737411459`; scan: 7 Lean
files, 1391 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
`lean/GapNext/SU2Strong.lean` and the balanced flip observable: the explicit
small-`β` region `0 ≤ β ∧ β * 32(N+1)^4 ≤ 1/2` gives the coefficient bound
`C_{V,j} ≤ ((4β)/4) * b_j / (1 − 3(4β))` with `b_j = 2 * 32(N+1)^4`; the orbit
count is kept as the named hypothesis `SU2OrbitCountBound`, and
`su2_strong_coupling_conditional` proves `DSh` from those two conditions. The
old one-class full-torus cube datum does not satisfy the orbit count; the
uniform `K_c ≤ α N_n` for all `k` and the weak-coupling side stay open. Runs
`51736395095` and `51736896797` failed only in proof-script lines; commits
`2039e1c` and `a0b7d29` fixed them. Details in [su2-setup.md](su2-setup.md)
and [gaps-next.md](gaps-next.md).

SU(2) boundary-datum run [51742711783](https://github.com/beli7393/yang-mills-base/actions/runs/51742711783)
(`beli7393/yang-mills-base@4675628…#lean`) finished `success`: `lake build`
exit 0 in 27.9 s, artifact `lean-audit-merged-51742711783`; scan: 8 Lean
files, 2142 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
[`report/su2-strong.md`](su2-strong.md) and
`lean/GapNext/SU2Boundary.lean`: the boundary-only datum has 64 classes, the
sharp change constant `boundaryD = 32`, class weight `64`, and a proved orbit
count for `N ≥ 3`; at `N = 2` the target is `117/4`, with exact shortfall
`139/4`. `su2_boundary_strong_coupling` proves `DSh` from `SU2SmallBeta` and
`SU2BoundaryLarge` alone, with no orbit-count hypothesis. Uniform-in-`k`,
weak coupling, and the full Haar SU(2) measure stay open; no Clay claim.
Earlier runs `51739043853`, `51739648963`, `51740316053`, `51741123253`, and
`51741926512` failed in proof-script lines of `SU2Boundary.lean`; commits
`eac42be`, `1338197`, `ef2cae3`, `2a0d5a5`, and `4675628` fixed them. Details
in [su2-strong.md](su2-strong.md).

Block-influence run [51745513882](https://github.com/beli7393/yang-mills-base/actions/runs/51745513882)
(`beli7393/yang-mills-base@b52a00d…#lean`) finished `success`: `lake build`
exit 0 in 35.8 s, artifact `lean-audit-merged-51745513882`; scan: 9 Lean
files, 2425 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
[`report/block-influence.md`](block-influence.md) and
`lean/GapNext/BlockInfluence.lean`: `d_k(x,y)` is the total-variation change
of block `y`'s conditional law when block `x`'s boundary datum changes;
`SU2BlockContraction` is a named hypothesis; `su2_DSh_of_block_contraction`
proves the class bound with `blockAlpha B alpha = (1 + (B − 1) alpha)/B < 1`;
`oneCubeEstimate_of_block_contraction` proves `OneCubeEstimate` with uniform
constant `(1 + alpha)/2 < 1`. The contraction bound at crossover and weak
coupling is open research; honest chance about 10 percent. The small-`β`
restriction stays in place, and the `N = 2` shortfall `139/4` remains (one
link weighs `64 > 117/4`). First run `51744801049` failed on proof-script
details; `b52a00d` fixed them. Details in [block-influence.md](block-influence.md).

Real-block-system run [51748905301](https://github.com/beli7393/yang-mills-base/actions/runs/51748905301)
(`beli7393/yang-mills-base@b23ae4b…#lean`) finished `success`: `lake build`
exit 0 in 44.6 s, artifact `lean-audit-merged-51748905301`; scan: 10 Lean
files, 3138 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds
`lean/GapNext/SU2BlockSystem.lean`: block scale `R = 2`, block count
`B = (M + 1)^4 = N_n`, block conditional kernel proved as a probability
kernel, real block influence `d_k(x,y)`, strong-coupling row sums at most
`1/4` for `SU2SmallBeta (2M+1) β`, and `DSh` with constant `5/8`. A numeric
`Q8` test shows `su2Influence` increases with `β`; monotone decrease is false
and crossover/weak coupling stay open. First run `51748118940` failed on
proof-script details; `b23ae4b` fixed them. Details in
[block-influence.md](block-influence.md).

Volume-independent strong-coupling run
[51752055859](https://github.com/beli7393/yang-mills-base/actions/runs/51752055859)
(`beli7393/yang-mills-base@188f4f4…#lean`) finished `success`: `lake build`
exit 0 in 58.4 s, artifact `lean-audit-merged-51752055859`; scan: 10 Lean
files, 3421 lines, **`sorry=0`**, `admit=0`, `axiom decl=0`. It adds the fixed
cutoff `β₀ = 1/2048`, `SU2BlockUniformBeta β := 0 ≤ β ∧ β ≤ β₀` with no `N`,
local support of at most five blocks, row sums at most `alpha = 1/2` for all
`M`, and `DSh` with uniform constant `3/4`. The old `SU2SmallBeta` lemma is
kept for reference only. Strong coupling is now uniform in volume; the missing
piece is only crossover and weak coupling. Runs `51751092020` and `51748118940`
failed on proof-script details; `188f4f4` and `b23ae4b` fixed them. Details in
[block-influence.md](block-influence.md).

## Headline findings

- `mrdouglasny/lgt`: exists; GitHub Actions `lake build` success (run
  `51700252265`); scan gives 0 `sorry` and 0 `axiom` declarations; proves only
  the strong-coupling lattice mass gap for `U(n)`. Claim in `sources.md` is
  true as stated. Details are in [lean-audit.md](lean-audit.md).
- `xiyin137/OSreconstruction`: exists; GitHub Actions `lake build` success (runs
  `51702445165`, `51700252265`, `51708564534`); the 3 `sorry` tokens are
  intentional comparator placeholders in `Challenge.lean`, excluded from the
  library. Proves Euclidean-to-Wightman reconstruction **from OS axioms that
  the package does not construct**. Comparator in run `51708564534`: strict
  sandboxed mode failed (Landlock ABI v8 vs required v9); unsandboxed
  `--development` mode passed with kernel acceptance (`Your solution is okay!`).
- `mrdouglasny/reflection-positivity`: exists; GitHub Actions `lake build`
  success (runs `51702445128`, `51700252265`); 0 `sorry`; the chessboard
  estimates claimed in `sources.md` are a stub, not proved.
- Six J-repositories/preprints claim a full proof. None is a complete
  machine-checked 4D continuum proof; the specific defects and first unchecked
  steps are listed in [lean-audit.md](lean-audit.md).
- First missing lemma started: `YangMillsGapNext.onebox_pressure_bound` in
  [`lean/GapNext/OneBox.lean`](../lean/GapNext/OneBox.lean) builds in run
  `51709652902` with 0 `sorry`; its dominance hypothesis is now named
  `OneBoxOneCubeBound`. It proves only the conditional reduction from that
  dominance bound and `StarBoundOK` to the base-box certificate; the analytic
  one-cube estimate remains open.
- OneCube gate started: [`lean/GapNext/OneCube.lean`](../lean/GapNext/OneCube.lean)
  states the paper's `D(n, α)` as `YangMillsGapNext.OneCubeEstimate` and builds
  in run `51729250910` with **0 `sorry`** (4 files, 577 lines). Route A fails
  in the small-lattice forest-gauge model (`report/forest-gauge.md`); Route B
  proves the plan fields and reduction, refutes the old `IsWilsonTuning`-only
  step with `blowupTuning`, and leaves the uniform average as the explicit
  hypothesis `hU` of `oneCubeEstimate_of_wilson_tuning`; see
  [`report/resampling-gap.md`](resampling-gap.md). A concrete finite
  restricted model now proves `UniformAverageStep` and `OneCubeEstimate` with
  explicit `α = 2/3`, `ℓ = 2` in run `51732661767` (`sorry=0`); it is not
  SU(2) Yang–Mills, and `hU` for SU(2) stays open. A finite-volume SU(2)
  Wilson setup now builds in run `51734869156` (`sorry=0`) with a finite
  partition function, conditional link kernels, and the deterministic and
  strong-coupling algebraic steps; the uniform bound for the actual SU(2)
  measure is still open. A further SU(2) strong-coupling file now proves the
  single-link coefficient hypothesis in the explicit small-`β` region
  `0 ≤ β ∧ β * 32(N+1)^4 ≤ 1/2` in run `51737411459` (`sorry=0`), with the
  orbit count named as `SU2OrbitCountBound` and a conditional `DSh` theorem;
  the old one-class full-torus datum does not prove the orbit count. A new
  boundary-only 64-class datum in `SU2Boundary.lean` now proves the orbit
  count for `N ≥ 3` (and records the exact `N = 2` shortfall `139/4`), so
  `DSh` follows from `SU2SmallBeta` and `N ≥ 3` alone. A block-influence bridge
  in `BlockInfluence.lean` now proves the conditional route past strong
  coupling: named `SU2BlockContraction` plus a scale bound gives
  `OneCubeEstimate` with `blockAlpha B alpha = (1 + (B − 1) alpha)/B` and
  uniform constant `(1 + alpha)/2`; the real block system in
  `SU2BlockSystem.lean` now proves the volume-independent row bound `≤ 1/2`
  and `DSh` with constant `3/4` for fixed `β₀ = 1/2048` (no `N`) in run
  `51752055859` (`sorry=0`); strong coupling is uniform in volume, and only
  the tuning-level contraction through crossover and weak coupling stays open,
  with honest chance about 10 percent. The paper
  leaves the uniform bound open; the review is in
  [`report/uniform-bound-review.md`](uniform-bound-review.md). See
  [gaps-next.md](gaps-next.md).
