# Gaps and next lemmas

Status date: 2026-12-25. **No proof of the Clay problem is complete.** These
three pieces are the strongest audited candidates. They are ordered by how much
of the full 4D Yang–Mills proof each one unlocks. "Claim status" follows the
audit legend in [lean-audit.md](lean-audit.md): checked, unchecked, unrefereed.

## 1. Anaxia 4Y-M: one-box reduction and the conditional one-cube gap

**Exact theorem (Lean, checked statically; build not run through this audit's workflow).**
`YangMills.OneBox.onebox_gap` in `YangMills/OneBox.lean` (lines 59–67):

```lean
theorem onebox_gap (X : ℕ → ℝ → ℝ) (hcont : ContinuousOn (X 0) (Set.Ici 0))
    (x βtop : ℝ) (hC : ∀ b, 0 ≤ b → b ≤ βtop → X 0 b ≤ x) (n : ℕ) (β : ℝ)
    (hne : ({b | 0 ≤ b ∧ X n β ≤ X 0 b} : Set ℝ).Nonempty)
    (hE : sInf {b | 0 ≤ b ∧ X n β ≤ X 0 b} ≤ βtop) (t : ℝ)
    (hlow : Real.log (1 + Real.exp (-t)) ≤ X n β) :
    Real.log (1 / (Real.exp x - 1)) ≤ t
```

The paper claim (README, "What the paper proves") is conditional: for 4D
SU(2) Yang–Mills in every Wightman continuum limit along the asymptotic-freedom
tuning, the mass gap is `Δ = t₀⁻¹ log(63/32)`, **given** one pressure bound
`(P)` on a fixed-size box, uniform in the lattice spacing. The Lean file proves
the abstract reduction, not `(P)` and not the existence of the continuum limit.
Repository: <https://github.com/anaxia-research/4Y-M>, commit `3f9d60d`
(2026-12-24). Actions scan in run
[51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534):
107 Lean files, 23,490 lines, 0 `sorry`, 0 `admit`, 0 `axiom` declarations;
`axioms.txt` reports 3,076 theorems using only `propext`, `Classical.choice`,
`Quot.sound`. Claim status: **build checked** in GitHub Actions run
`51708564534` (`lake build` exit 0 in 606.9 s); **unrefereed** (preprint, no
peer review).

**Gaps.**
- Bound `(P)` is a hypothesis. It is not proved.
- The exact-arithmetic box certificate covers only `0 ≤ b ≤ 1/3` on the
  `2024³ × 1012` lattice. Certified tails stop near `β = 0.3626`; README line
  153 says `D^rest` is not bounded, so the first strip beyond `β = 0.3626`
  remains to be established.
- The paper's Theorem 13.15/Corollary 13.17 is a paper theorem, not a Lean
  theorem in this repository. No Lean declaration constructs a 4D Wightman
  theory or proves the Clay statement.

**First crisp missing lemma.** Prove the one-box pressure bound, e.g.
`X(1012; b) ≤ x*` for all `b` on the tuning range, uniformly in the lattice
spacing; equivalently prove the one-cube Dobrushin–Shlosman estimate under the
continuum tuning. This single estimate unlocks the conditional mass-gap theorem
for every Wightman continuum limit (gap-map pieces 4 and 5).

**Started in this project (2026-12-25).** File
[`lean/GapNext/OneBox.lean`](../lean/GapNext/OneBox.lean), one lemma:

```lean
theorem onebox_pressure_bound
    (X : PressureFamily) (ψ : ℝ → ℝ)
    (hcube : OneBoxOneCubeBound X ψ) (hstar : StarBoundOK ψ) :
    BaseBoxCertificate X
```

Here `PressureFamily := ℕ → ℝ → ℝ`, `betaTop = 1/3`, `xStar = 1/28684`,
`BaseBoxCertificate X` is `∀ b, 0 ≤ b → b ≤ betaTop → X 0 b ≤ xStar`,
`OneBoxOneCubeBound X ψ` is `∀ b, 0 ≤ b → b ≤ betaTop → X 0 b ≤ ψ b`, and
`StarBoundOK ψ` is `∀ b, 0 ≤ b → b ≤ betaTop → ψ b ≤ xStar`. The proof is the
transitivity step `(hcube b hb0 hb).trans (hstar b hb0 hb)`. The old placeholder
name `OneCubeEstimate X ψ` was renamed to `OneBoxOneCubeBound X ψ` on
2026-12-25 because `OneCubeEstimate` now names the paper's `D(n, α)` in
`GapNext.OneCube`; see below.

- **Build:** success in GitHub Actions run
  [51709652902](https://github.com/beli7393/yang-mills-base/actions/runs/51709652902)
  on remote commit `f20cf2d0f1286e90dbeb2230a5c12969f660a754` (target
  `beli7393/yang-mills-base@f20cf2d…#lean`): `lake build` exit 0 in 11.6 s
  (8,477 jobs, cache hit), artifact `lean-audit-merged-51709652902`. Scan:
  **2 Lean files, 0 `sorry`, 0 `admit`, 0 `axiom` declarations**. The first
  attempt (run `51708564583`) failed because `betaTop` and `xStar` needed
  `noncomputable`; that error is fixed and the green run is the later one.
- **What closed:** the exact conditional reduction from the one-cube estimate
  and the numeric star bound to the base-box certificate. Only that reduction
  is machine-checked; the theorem assumes both hypotheses.
- **What remains:** `OneBoxOneCubeBound X ψ` is not proved for the actual 4D
  SU(2) lattice pressure, and no specific `ψ` or analytic estimate is
  constructed. `StarBoundOK ψ` is also a hypothesis here; the numeric
  `1/28684` inequality lives in Anaxia's `StarCert.lean`, not in this file.
- **Next missing step:** take Anaxia's `starBound_third` / `certificate_third`
  (or restate its star bound) as a concrete `ψ` with `StarBoundOK ψ`, then
  attack the actual analytic input (the one-cube Dobrushin–Shlosman estimate
  uniform along the continuum tuning).

### The `OneCubeEstimate` gate: exact statement and sub-lemmas (2026-12-25)

**Source choice.** Earlier `GapNext.OneBox` used the placeholder
`OneCubeEstimate X ψ := ∀ b ∈ [0, 1/3], X 0 b ≤ ψ b`. That is not the one-cube
estimate of the papers. The selected exact version is `D(n, α)` from
**Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood and
Tristan Romanov, “One Cube Estimate Implies the Yang–Mills Mass Gap”
(hexagon:2610.00341v3), Section X, Definition 42, Theorem 43, Theorem 45, and
Section X.G item (D), p. 34**. The Anaxia companion `4Y-M` uses a one-cube datum
`(M°)` (`ψ_T ≤ 1/4097`); this report uses `D(n, α)` as the paper version.

**Statement in Lean.** File [`lean/GapNext/OneCube.lean`](../lean/GapNext/OneCube.lean)
(imported by `lean/GapNext.lean`):

```lean
noncomputable def Ntrans (n : ℕ) : ℝ := ((n : ℝ) / 2) ^ 4

structure CubeData (n : ℕ) where
  Link : Type
  [decEq : DecidableEq Link]
  cube : Finset Link              -- V
  out : Finset Link               -- A \ V
  hout_disjoint : Disjoint cube out
  classOf : Link → Fin 64         -- class modulo 2Z^4
  C : Link → ℝ                    -- C_{V,j}
  C_nonneg : ∀ j, 0 ≤ C j

noncomputable def CubeData.classInfluence {n : ℕ} (D : CubeData n) (c : Fin 64) : ℝ :=
  letI := D.decEq
  ∑ j ∈ D.out.filter (fun j => D.classOf j = c), D.C j

def DSh {n : ℕ} (D : CubeData n) (α : ℝ) : Prop :=
  ∀ c : Fin 64, D.classInfluence c ≤ α * Ntrans n

structure TuningFamily where
  a : ℕ → ℝ                       -- spacing, a k > 0, a k → 0
  β : ℕ → ℝ                       -- coupling, β k → ∞
  n : ℕ → ℕ                       -- even cube side, n k ≥ 2
  hn : ∀ k, 2 ≤ n k
  heven : ∀ k, Even (n k)
  ha_pos : ∀ k, 0 < a k
  ha_zero : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → a k < ε
  hβ_unbounded : ∀ B : ℝ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B ≤ β k
  data : ∀ k : ℕ, CubeData (n k)

def OneCubeEstimate (F : TuningFamily) : Prop :=
  ∃ α ℓ : ℝ, 0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    ∀ k : ℕ, DSh (F.data k) α ∧ (F.n k : ℝ) * F.a k ≤ ℓ
```

This is abstract about the Wilson Gibbs measure: the file does not construct
the SU(2) specification, the transfer matrix, or the continuum limit. It also
defines `physicalGap α ℓ = log(1/α)/(2ℓ)`, `alphaStar c0 n =
c0/(1−12c0)(20/n−8/n²)`, `alphaStarSU2 βW n = βW/(1−3βW)(5/n−2/n²)`, and
`IsWilsonTuning F` (`β k = βW k/4`, `βW k ≥ 0`).

**Sub-lemmas (12 named).** 11 closed; 1 conditional on the explicit `hU`.

| # | Name in `OneCube.lean` | Status |
|---:|---|---|
| 1 | `Ntrans_pos` | closed |
| 2 | `classInfluence_nonneg` | closed |
| 3 | `coeff_le_of_DSh` | closed |
| 4 | `alphaStar_pos` | closed |
| 5 | `alphaStarSU2_lt_one` | closed |
| 6 | `class_bound_of_coefficient_bound` | closed (conditional arithmetic of Prop. 68) |
| 7 | `physicalGap_pos` | closed |
| 8 | `physicalGap_le_latticeGap_div` | closed |
| 9 | `oneCubeEstimate_of_uniform_bounds` | closed |
| 10 | `oneCubeEstimate_class_bound` | closed |
| 11 | `strong_coupling_DSh` | closed, conditional on an unformalized single-link coefficient bound and orbit count |
| 12 | `oneCubeEstimate_of_wilson_tuning` | **conditional theorem proved, no `sorry`**; old `IsWilsonTuning`-only step is false (`blowupTuning`) |

**Route B — joint transverse-link resampling gap attacked (2026-12-25).**
Report [`report/resampling-gap.md`](resampling-gap.md) records the field audit.
In `OneCube.lean`, `canonicalJointResamplingPlan F` sets `budget k j = C_{V,j}`
and proves every plan field (`budget_nonneg`, `resampling_bound`) with no joint
law. `oneCubeEstimate_iff_exists_uniformAverageStep F` proves
`OneCubeEstimate F ↔ ∃ P, UniformAverageStep F P`. So all content is the
uniform average: fixed `α < 1` and `ℓ > 0`, class sums at most `α Ntrans`,
and `n_k a_k ≤ ℓ`. The old general statement from `IsWilsonTuning F` alone is
**false**: `blowupTuning` has `a k = 1/(k+1)`, `β k = k`, `n k = 2(k+1)²`,
`IsWilsonTuning blowupTuning` holds, but `n_k a_k = 2(k+1) → ∞`, so
`blowupTuning_no_scale_bound`, `blowupTuning_not_OneCubeEstimate`, and
`blowupTuning_not_exists_uniformAverageStep` hold. The former general theorem
is refuted by `not_forall_exists_jointResamplingPlan_of_wilson_tuning`.
`oneCubeEstimate_of_wilson_tuning (F) (hW) (hU)` is now proved with no
`sorry`, where `hU : ∃ P, UniformAverageStep F P` is the explicit missing
analytic input. **Verdict: the old general step fails; conditional reduction
holds.** Evidence: the build is green with `sorry=0` (run `51729250910`, 4
files, 577 lines). Sub-lemma 11 still assumes
`C_{V,j} ≤ (β_W/4) b_j/(1−3β_W)` and `∑_{j∈c\V} b_j ≤ 10m³−2m²`; those
hypotheses are not proved here for the Wilson measure.

**Restricted model with a proved uniform average (2026-12-25).** Report
[`report/restricted-model.md`](restricted-model.md) and Lean file
[`lean/GapNext/RestrictedModel.lean`](../lean/GapNext/RestrictedModel.lean).
The model keeps `n = 2` fixed (`Ntrans 2 = 1`) and couples two binary
transverse links with Gibbs weights `2` for equal states and `1` for unequal
states (`Z = 6`). The conditional influence is `(2-1)/(2+1) = 1/3`; the two
boundary links give class sum `K_0 = 2/3`. The tuning uses `n_k = 2`,
`a_k = 1/(k+1)`, `β_k = k`, and `βW_k = 4k`. Lean proves
`restrictedTuning_isWilson`, `restricted_class_sum_le`,
`restricted_uniformAverageStep` (with `α = 2/3`, `ℓ = 2`), and
`restricted_OneCubeEstimate`. **Build:** success in run
[51732661767](https://github.com/beli7393/yang-mills-base/actions/runs/51732661767)
on commit `dc74f4f…`: `lake build` exit 0 in 16.2 s, **5 Lean files, 731
lines, `sorry=0`, `admit=0`, `axiom decl=0`**. Earlier restricted-model runs
`51730663056`, `51731201503`, `51731681923`, and `51732168549` failed only in
proof-script lines of `restricted_class_sum_le`; commits `a1e7a56`, `1b918cc`,
`73179db`, and `dc74f4f` fixed them. **Verdict:** the bound is proved for this
finite restricted model, but the model is not SU(2) Yang–Mills; `hU` for the
actual SU(2) Wilson tuning remains open. The `blowupTuning` refutation and the
conditional theorem `oneCubeEstimate_of_wilson_tuning` are unchanged.

**SU(2) Wilson Gibbs setup (2026-12-25).** Report
[`report/su2-setup.md`](su2-setup.md) and Lean file
[`lean/GapNext/SU2Setup.lean`](../lean/GapNext/SU2Setup.lean). The file sets up
a finite-volume SU(2) Wilson model on a 4D torus. Link values lie in SU(2)
(unit quaternions); the finite approximation is the eight quaternion units
`Q8`. It defines the plaquette holonomy, Wilson weight
`exp (β * plaquetteSum)`, finite partition function as a finite sum, Gibbs
probability, and single-link conditional kernels `condPartition`/`condKernel`.
It proves `weight_pos`, `partition_pos`, `gibbs_sum_one`,
`condKernel_nonneg`, `condKernel_sum_one`, the deterministic step
`su2_classInfluence_le_budget_sum`, `su2_DSh_of_class_budget`,
`su2_uniformBound_of_budgets`, and the strong-coupling implication
`su2_strong_coupling_DSh`. **Build:** success in run
[51734869156](https://github.com/beli7393/yang-mills-base/actions/runs/51734869156)
on commit `429e476…`: `lake build` exit 0 in 21.2 s, **6 Lean files, 1031
lines, `sorry=0`, `admit=0`, `axiom decl=0`**. The first SU2 run
`51734343475` failed on four proof-script details; `429e476` fixed them.
**Verdict:** the specification and non-analytic pieces are proved; the uniform
bound `K_c ≤ α N_n` for the actual SU(2) measure and the two cluster-expansion
hypotheses remain open. The character/cluster expansion (Gemini strategy 1)
fits Lean first; see the arm-strategy comparison in the report.

**SU(2) strong-coupling coefficient bound (2026-12-25).** File
[`lean/GapNext/SU2Strong.lean`](../lean/GapNext/SU2Strong.lean) adds the
explicit small-`β` region `SU2SmallBeta N β := 0 ≤ β ∧ β * 32(N+1)^4 ≤ 1/2`
and proves `su2_coefficient_bound_small_beta`:
`C_{V,j} ≤ ((4β)/4) * (2 * strongD N) / (1 − 3(4β))` with
`strongD N = 32(N+1)^4`, using a balanced flip observable, `|χ| ≤ 1`, a weight
ratio `≤ 1 + 2βD(N)`, and `|condFlipMean| ≤ 2βD(N)`. The orbit count is the
named missing hypothesis `SU2OrbitCountBound N β`; `su2_strong_coupling_conditional`
proves `DSh (su2CubeData N β) (alphaStarSU2 (4β) (N+1))` from `SU2SmallBeta`
and `SU2OrbitCountBound`. The current `su2CubeData` puts all torus links in
one class, so it does not discharge the orbit count. **Build:** success in run
[51737411459](https://github.com/beli7393/yang-mills-base/actions/runs/51737411459)
on commit `a0b7d29…`: `lake build` exit 0 in 25.5 s, **7 Lean files, 1391
lines, `sorry=0`, `admit=0`, `axiom decl=0`**. Earlier runs `51736395095` and
`51736896797` failed in proof-script lines; `2039e1c` and `a0b7d29` fixed them.
**Verdict:** the coefficient hypothesis is proved at strong coupling; the
orbit count on the old one-class datum is not proved (and is false there); a
uniform `K_c ≤ α N_n` for all `k` and the weak-coupling side remain open; no
Clay claim.

**SU(2) boundary datum and proved orbit count (2026-12-25).** Report
[`report/su2-strong.md`](su2-strong.md) and Lean file
[`lean/GapNext/SU2Boundary.lean`](../lean/GapNext/SU2Boundary.lean). The new
datum `su2BoundaryData N β hN` has `Link := Fin 8 × Fin 8` (eight boundary
links times eight `Q8` values), `classOf := boundaryClass : Fin 8 × Fin 8 →
Fin 64`, `out := Finset.univ`, `cube := ∅`; interior links are summed out.
It proves the sharp one-link change bound `boundaryD = 32`, weight
`2 * boundaryD = 64`, and `su2_boundary_orbit_count`: for every one of the
64 classes, the class sum is `≤ 10m³ − 2m²` with `m = (N+1)/2`, for
`SU2BoundaryLarge N := 3 ≤ N`. At `N = 2` this fails exactly: target `117/4`,
weight `64`, shortfall `139/4` (`su2_boundary_orbit_target_at_two`,
`su2_boundary_orbit_shortfall_at_two`, `su2_boundary_orbit_fails_at_two`).
The restated theorem `su2_boundary_strong_coupling` proves
`DSh (su2BoundaryData N β hN) (alphaStarSU2 (4β) (N+1))` from
`SU2SmallBeta N β` and `SU2BoundaryLarge N` alone, with no orbit-count
hypothesis. **Build:** success in run
[51742711783](https://github.com/beli7393/yang-mills-base/actions/runs/51742711783)
on commit `4675628…`: `lake build` exit 0 in 27.9 s, **8 Lean files, 2142
lines, `sorry=0`, `admit=0`, `axiom decl=0`**. Earlier runs `51739043853`,
`51739648963`, `51740316053`, `51741123253`, and `51741926512` failed in
proof-script lines; `eac42be`, `1338197`, `ef2cae3`, `2a0d5a5`, and `4675628`
fixed them. **Verdict:** at strong coupling, the boundary datum has both the
coefficient bound and the orbit count, so `DSh` follows from `SU2SmallBeta`
and `N ≥ 3` alone. Uniform-in-`k`, weak coupling, and the full Haar SU(2)
measure remain open; no Clay claim.

**Block influence bridge and road past strong coupling (2026-12-25).** Report
[`report/block-influence.md`](block-influence.md) and Lean file
[`lean/GapNext/BlockInfluence.lean`](../lean/GapNext/BlockInfluence.lean).
`BlockInfluence B` carries a conditional law of block `y` when block `x`'s
boundary datum changes; `d x y` is the total-variation change. The named
hypothesis `SU2BlockContraction F S alpha` states
`0 <= alpha`, `alpha < 1`, and `sum_{x != y} d_k(x,y) <= alpha` at every scale.
`su2_DSh_of_block_contraction` proves the bridge: if row sums are at most
`alpha`, then `DSh D (blockAlpha B alpha)` with block count `B = N_n` and
`blockAlpha B alpha = (1 + (B - 1) alpha) / B < 1` for `B >= 2`. The tuning
theorem `oneCubeEstimate_of_block_contraction` proves `OneCubeEstimate F`
from `SU2BlockContraction`, a scale bound `n_k a_k <= l`, and block data, with
uniform constant `(1 + alpha) / 2 < 1`. **Build:** success in run
[51745513882](https://github.com/beli7393/yang-mills-base/actions/runs/51745513882)
on commit `b52a00d…`: `lake build` exit 0 in 35.8 s, **9 Lean files, 2425
lines, `sorry=0`, `admit=0`, `axiom decl=0`**. **Verdict:** the TV definition,
bridge, constants, and conditional theorem are proved; the uniform block
contraction through crossover and weak coupling is open research today, and
`SU2BlockSystem` is not built for the actual SU(2) Wilson measure. Honest
chance that this route closes the full bound with current technology in five
to ten years: low, about 10 percent. The small-`beta` restriction in
`SU2Boundary.lean` stays in place. The `N = 2` failure is not repairable by a
class split: one link already weighs `64 > 117/4`, and a larger `Q8`-like
subgroup does not lower `boundaryD = 32`. No Clay claim.

**Real SU(2) block system at strong coupling (2026-12-25).** Report
[`report/block-influence.md`](block-influence.md) and Lean file
[`lean/GapNext/SU2BlockSystem.lean`](../lean/GapNext/SU2BlockSystem.lean).
For torus side `n = 2 * M + 2`, the file defines block scale `R = 2`, block
count `B = (M + 1)^4 = N_n`, block states, the block conditional kernel
`blockKernel`, and proves it is a probability kernel (`blockPartition_pos`,
`blockKernel_nonneg`, `blockKernel_sum_one`). The induced
`realBlockInfluence` is a `BlockInfluence B`. In the same small-`β` region
`SU2SmallBeta (2 * M + 1) β`, one boundary-link change gives weight ratio at
most `1 + 64 β` and block-law TV at most `(1 + 64 β)^2 - 1 ≤ 192 β`; hence
row sums are at most `B * 192 β ≤ 3 / 16 < 1 / 4`. Thus
`su2_real_block_contraction_strong` proves the row-sum part at one scale with
`alpha = 1 / 4`, and `su2_real_block_DSh_strong` gives `DSh` with uniform
constant `5 / 8`. **Build:** success in run
[51748905301](https://github.com/beli7393/yang-mills-base/actions/runs/51748905301)
on commit `b23ae4b…`: `lake build` exit 0 in 44.6 s, **10 Lean files, 3138
lines, `sorry=0`, `admit=0`, `axiom decl=0`**; first run `51748118940` failed
on proof-script details, `b23ae4b` fixed them. **Verdict:** the real block
system and one-scale strong-coupling contraction are proved; the tuning-level
`SU2BlockContraction` (whose coupling tends to infinity) and crossover or weak
coupling stay open. A numeric `Q8` test shows `su2Influence` increases with `β`
(not monotone decreasing); this is a counterexample to the direction, not a
proof of contraction failure. Honest chance remains about 10 percent; no Clay
claim.

**Volume-independent strong-coupling fix (2026-12-25).** Report
[`report/block-influence.md`](block-influence.md) and the same Lean file fix the
volume-dependent region. The new fixed cutoff is **`β₀ = 1 / 2048`** with
`SU2BlockUniformBeta β := 0 ≤ β ∧ β ≤ β₀` (no `N` in the condition). Using
the explicit character/heat-kernel coefficient-ratio bound `K(β) = 1 + 64 β`
and local support of at most five blocks, `K(β)^2 - 1 ≤ 192 β`, and
`5 * 192 β ≤ 15/32 < 1/2`. Thus `su2_real_block_contraction_uniform` proves
row sums at most **`alpha = 1 / 2` for every `M`**, and
`su2_real_block_DSh_uniform` gives `DSh` with uniform constant **`3 / 4`**
(`(1 + 1/2)/2`). The old `SU2SmallBeta` lemma is kept for reference, but the
new theorems do not use it. **Build:** success in run
[51752055859](https://github.com/beli7393/yang-mills-base/actions/runs/51752055859)
on commit `188f4f4…`: `lake build` exit 0 in 58.4 s, **10 Lean files, 3421
lines, `sorry=0`, `admit=0`, `axiom decl=0`**. **Verdict:** strong coupling is
now uniform in volume; the missing piece of this route is only crossover and
weak coupling (and the tuning-level all-scale assertion). Honest chance stays
about 10 percent; no Clay claim.

**Route A — forest/axial gauge failure test (2026-12-25).** Report
[`report/forest-gauge.md`](forest-gauge.md) and Lean file
[`lean/GapNext/ForestGauge.lean`](../lean/GapNext/ForestGauge.lean). On the
small lattice `d = 1`, `n = 2`, the massless `t = 0` quadratic forest-gauge
model of Proposition 64 (pp. 34–35) has Dirichlet Laplacian
`L_2 = [[2,-1],[-1,2]]`, `G = (1/3)[[2,1],[1,2]]`, and
`K_c = G_{0,1} + G_{1,1} = 1 = N_2`. Thus `D(2, α)` forces `1 ≤ α` and fails
for every `α < 1`. The Lean toy `forestToyData` (one outside link with
`C = 1`, one class, `Ntrans 2 = 1`) proves `forestToy_fails_DSh` for `α < 1`
and `forestToy_holds_at_one`. **Verdict: fails in the small-lattice
forest-gauge model.** It does not prove failure for the actual 4D SU(2)
Wilson theory; the actual forest-gauge obstruction remains unclear. Evidence:
at `t = 0`, `K_c = 1 = N_2`, so no fixed `α < 1` can hold at the same
constant. Earlier build attempts `51725686399` and `51726139473` failed at the
`ForestGauge` toy lemma; `9ac756e` fixed it.

**Former explicit-constant version (kept as helper only).** `scaleConstant` and
`DSh_mono` remain defined in `OneCube.lean`; the earlier assumption of
`DSh (F.data k) (scaleConstant ...)` at every scale is no longer the final
sub-lemma 12 statement.

**Open risk — uniform-bound review (2026-12-25).** Fresh-eyes review in
[`report/uniform-bound-review.md`](uniform-bound-review.md) (24 lines). The
paper's Theorems 43 and 45 are explicit in the fixed constants `α, ℓ`
(pp. 21–22). The paper does not close them along the tuning: §X.G p. 34 states
`(D)` as unproved, Proposition 68 p. 36 is strong-coupling only, and p. 37
says it does not extend the range. Risks: `(D)` can fail in the forest/axial
gauge if gauge-fixed links fluctuate on all scales (Remark 63 p. 34; the
Gaussian `t=0` case has `α_n=1`, pp. 34–35); `(D)` forces gauge-fixed disorder
at a fixed physical scale that is not proved (pp. 37, 40); single-line
conditional-law bounds cannot give it along the tuning (Prop. 77, p. 41); and
scale control needs `n_k a_k ≤ ℓ` and a lower bound growing like
`(b/log b)^{1/4}` (p. 40). This is an open risk, not a completed step.

- **Build (final green run):** [51729250910](https://github.com/beli7393/yang-mills-base/actions/runs/51729250910)
on remote commit `602d53b01c8b092b0af11ec1053fd05a8298d6fe`, target
`beli7393/yang-mills-base@602d53b…#lean`: `lake build` exit 0 in 15.3 s
(8,478 jobs, cache hit), artifact `lean-audit-merged-51729250910`. Scan:
**4 Lean files, 577 lines, `sorry=0`, `admit=0`, `axiom decl=0`**. Runs
`51728080070` and `51728626859` failed in the new `blowupTuning` lemmas; commits
`9daa4f3` and `602d53b` fixed the field expression and removed two redundant
tactics. Run `51726722739` (`9ac756e…`, 4 files, 468 lines) had `sorry=1` at
the old `exists_jointResamplingPlan_of_wilson_tuning`. Zero `sorry` does not
prove the missing uniform average; that analytic input is the explicit
hypothesis `hU`.

**Next missing steps in order.**
1. Prove `SU2BlockContraction` for the actual SU(2) Wilson measure at block
   scale `R = 2` beyond the strong-coupling region: `SU2BlockSystem.lean` now
   builds the real block partition and conditional kernel and proves row sums
   at most `alpha = 1 / 2` for the fixed volume-independent cutoff
   `β₀ = 1 / 2048`, with uniform `DSh` constant `3 / 4`; strong coupling is
   uniform in volume, and only the tuning-level all-scale bound through
   crossover and weak coupling is open research. The small-`β` restriction in
   `SU2Boundary.lean` remains in place this turn.
2. Supply the explicit hypothesis `hU : ∃ P, UniformAverageStep F P` for the
   actual SU(2) Wilson tuning: build the joint transverse-link coupling inside
   the cube (p. 41) and prove the uniform class average with fixed `α < 1` and
   `n_k a_k ≤ ℓ`, or show failure in the actual SU(2) forest gauge and move to
   block-averaged variables (p. 34). The old step from `IsWilsonTuning` alone
   is false (`blowupTuning`); the small-lattice Route A test also fails for the
   massless Gaussian model at `t = 0`; the actual SU(2) case is open.
3. Formalize the transfer-matrix spectral gap `log(1/α)/(2n)` (Theorem 43)
   and the continuum physical gap `m_* = log(1/α)/(2ℓ)` (Theorem 45), then
   connect the resulting Euclidean data to OS reconstruction.

## 2. OSreconstruction: Euclidean-to-Wightman reconstruction

**Exact theorem (Lean, checked statically; GitHub Actions build success,
runs `51702445165` and `51700252265`).**
`os_to_wightman` in
`os-reconstruction/OSReconstruction/Wightman/Reconstruction/Main.lean`
(lines 30–34):

```lean
theorem os_to_wightman (OS : OsterwalderSchraderAxioms d)
    (linear_growth : OSLinearGrowthCondition d OS) :
    ∃ (Wfn : WightmanFunctions d),
      IsWickRotationPair OS.schwinger Wfn.W
```

The package also states `wightman_to_os`, `os_to_wightman_osii_original`, and
`wightman_to_os_axioms`; three comparator targets are
`OSReconstruction.e_to_r_specification`, `e_to_r_osii_specification`, and
`r_to_e_specification`. Repository:
<https://github.com/xiyin137/OSreconstruction>, commit `cf0904e` (2026-11-02).
Static scan: 855 Lean files, 349,419 lines; the only 3 `sorry` tokens are in
`os-reconstruction/verification/comparator/Challenge.lean`, the comparator's
intentional placeholder file, excluded from `defaultTargets`. No project axiom
declarations. Claim status: **checked statically and build checked** in GitHub
Actions (`lake build` exit 0; see [lean-audit.md](lean-audit.md)). Comparator
in run `51708564534`: **strict mode failed with exit 1** at the run sandbox
(Landlock ABI v8 on the runner, v9 required); **development mode** (explicitly
unsandboxed, `--development`) built `Solution`, exported `e_to_r`, `e_to_r_osii`,
`r_to_e`, and the Lean default kernel accepted the solution (`Your solution is
okay!`); combined post command exit 0 in 575.9 s. Strict sandboxed comparator:
**unchecked**; development comparator: **checked** in Actions; **unrefereed**.

**Gaps.**
- The forward theorem assumes `OsterwalderSchraderAxioms d` and an
  arity-dependent `OSLinearGrowthCondition`. The package does not inhabit
  either one, and it explicitly constructs no Yang–Mills theory.
- The reverse theorem does not assert E0-prime growth; operator/GNS
  reconstruction is outside the package.
- A 4D Yang–Mills Euclidean measure satisfying these axioms is not provided.

**First crisp missing lemma.** Construct a weak limit of 4D SU(2) Wilson-lattice
Schwinger functions that satisfies OS1–OS4 (in particular OS3 reflection
positivity and Euclidean covariance) and the arity-linear growth condition.
Unlocks gap-map piece 2: it turns any Euclidean 4D Yang–Mills construction
into the Wightman theory required by the Clay statement.

## 3. lgt: strong-coupling lattice mass gap

**Exact theorem (Lean, checked statically; GitHub Actions build success,
run `51700252265`).**
`ym_mass_gap_rate_exists` in `LGT/MassGap/StrongCoupling.lean` (line 2180),
with `ym_mass_gap_exponential_decay` at line 2049:

```lean
theorem ym_mass_gap_rate_exists
    (n : ℕ) (hn : 1 ≤ n) (d N : ℕ) (hd : 2 ≤ d) (hN : 2 < N) [NeZero N]
    [CompactSpace (unitaryGroup (Fin n) ℂ)]
    [SecondCountableTopology (unitaryGroup (Fin n) ℂ)]
    [HasHaarProbability (unitaryGroup (Fin n) ℂ)]
    [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (β : ℝ) (hβ_pos : 0 < β)
    (hβ_small : β < 1 / (4 * ↑n * ↑(maxNeighbors d))) :
    ∃ (m : ℝ), 0 < m ∧ ∀ (plaq : Finset (LatticePlaquette d N))
        (p q : LatticePlaquette d N),
      |connected2pt ... p q| ≤
        32 * (↑n : ℝ) ^ 2 / (dobrushinAlpha n d β * (1 - dobrushinAlpha n d β)) *
          Real.exp (-m * latticePlaquetteDist d N p q)
```

Repository: <https://github.com/mrdouglasny/lgt>, commit `b8793cc`
(2026-07-21). Static scan: 31 Lean files, 10,060 lines, 0 `sorry`, 0 `admit`,
0 `axiom` declarations. Its own `formalization.yaml` limits the result to the
strong-coupling window and notes that the 2D Doeblin path and some RG
scale-transfer fields remain hypotheses. Claim status: **checked statically and
build checked** in GitHub Actions (`lake build` exit 0; see
[lean-audit.md](lean-audit.md)); **unrefereed**.

**Gaps.**
- Strong coupling only: `β < 1/(4 n maxNeighbors d)`. It does not reach the
  weak-coupling continuum regime.
- Fixed finite torus `(Z/N)^d`, `N ≥ 3`, `U(n)` (other compact groups need a
  `HasGaugeTrace` instance). No continuum limit, no local fields, no
  Poincaré action.
- No volume-uniform weak-coupling gap.

**First crisp missing lemma.** Prove a spectral gap for the 4D SU(2) Wilson
transfer matrix that is uniform in the spatial volume at weak coupling:
`∃ Δ₀ > 0, ∀ L, β, λ₁(T_L | Ω⊥) ≤ exp(-Δ₀)` in the weak-coupling window.
Unlocks gap-map pieces 3–5 from the lattice side: it moves the proved
strong-coupling mass gap toward the continuum regime that Anaxia's one-box
reduction and OSreconstruction consume.
