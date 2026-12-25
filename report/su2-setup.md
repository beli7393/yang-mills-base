# SU(2) Wilson Gibbs specification: setup and proved pieces

Date: 2026-12-25. Source target: hexagon:2610.00341v3 §X.G item (D), p. 34, and
pp. 40–41. **No proof of the Clay problem is complete.** This report records
what the finite SU(2) setup proves and what remains open.

## What the specification gives

File [`lean/GapNext/SU2Setup.lean`](../lean/GapNext/SU2Setup.lean) sets up a
finite-volume SU(2) Wilson model on the four-dimensional torus.

- **Link variables in SU(2).** `SU2` is the unit quaternion
  `a + b i + c j + d k`, i.e. SU(2) in its two-dimensional representation:
  `a^2 + b^2 + c^2 + d^2 = 1`. Multiplication and conjugation are quaternion
  multiplication and conjugation. The finite link-value set is the eight
  quaternion units `Q8`, mapped into `SU2` by `q8ToSU2`.
- **Torus and links.** `Point N = Fin 4 → Fin (N+1)` is the torus of side
  `N+1`; `LinkIdx N = Point N × Fin 4`; `Config N = LinkIdx N → Fin 8` is the
  set of link configurations.
- **Plaquette action.** `plaquette` forms
  `U_μ(x) U_ν(x+μ) U_μ(x+ν)^{-1} U_ν(x)^{-1}`. `chi U = a` is
  `(1/2) Re tr U`. `plaquetteSum` sums `chi` over all torus points and
  ordered direction pairs; `weight N β ω = exp (β * plaquetteSum ω)`.
- **Partition function.** `partition N β = ∑ ω : Config N, weight N β ω` is a
  finite sum over the eight values at each link. It is a computable real
  number for each finite `N` and `β`, without a Haar integral.
- **Conditional kernels.** `condPartition` and `condKernel` give the law of
  one link `j` with all other links held fixed. `condKernel_nonneg` and
  `condKernel_sum_one` prove that this is a probability kernel.
- **Class-average data.** `su2Influence N β j` is the absolute conditional
  flip mean from `condKernel`. `su2CubeData N β` is a `CubeData (N+1)` whose
  outside links are all torus links and whose single class is `0`.
  `SU2DSh N β α` states `D(N+1, α)` for this data. `SU2UniformBound a β N`
  states one fixed `α < 1`, one fixed `ℓ > 0`, the scale bound
  `(N k + 1) a k ≤ ℓ`, and `K_c ≤ α Ntrans (N k + 1)` at every scale `k`.

## Proved in Lean (run 51734869156, no `sorry`)

- `weight_pos`, `partition_pos`, `gibbs_nonneg`, `gibbs_sum_one`.
- `condPartition_pos`, `condKernel_nonneg`, `condKernel_sum_one`.
- `su2_classInfluence_le_budget_sum`: the deterministic budget-to-class-sum
  step for the finite SU(2) cube data.
- `su2_DSh_of_class_budget`: class budget sums `≤ α Ntrans (N+1)` imply
  `SU2DSh N β α`.
- `su2_uniformBound_of_budgets`: per-scale class budgets with one fixed
  `α < 1` and one fixed `ℓ > 0` imply `SU2UniformBound`.
- `su2_strong_coupling_DSh`: the Proposition 68 algebraic implication from
  the single-link coefficient bound `C_{V,j} ≤ (β_W/4) b_j/(1-3β_W)` and the
  orbit count `∑_{j∈c\V} b_j ≤ 10m³-2m²` to `D(n, alphaStarSU2 β_W n)`.

**Build:** success in GitHub Actions run
[51734869156](https://github.com/beli7393/yang-mills-base/actions/runs/51734869156)
on commit `429e47662564a8bfd5a0e53312eef82aa76dcd3e`: `lake build` exit 0 in
21.2 s, **6 Lean files, 1031 lines, `sorry=0`, `admit=0`, `axiom decl=0`**.
The first SU2 build, run `51734343475`, failed on four proof-script details;
commit `429e476` fixed them.

## Strong-coupling region: coefficient bound and 64-class orbit count proved

Run [51737411459](https://github.com/beli7393/yang-mills-base/actions/runs/51737411459)
(commit `a0b7d294447379677f925075de4dc6d8afef62c6`) proves the first
cluster-expansion hypothesis in an explicit small-`β` region. File
[`lean/GapNext/SU2Strong.lean`](../lean/GapNext/SU2Strong.lean) is added; the
`flipObs` in `SU2Setup.lean` is now balanced (`if g.val < 4 then 1 else -1`),
so the uniform classical mean is zero.

- **Small-`β` hypothesis.** `SU2SmallBeta N β` is `0 ≤ β` and
  `β * strongD N ≤ 1/2`, where `strongD N = 32 (N+1)^4`. This is the
  explicit numeric region; it is a hypothesis, not a proved range of the
  continuum tuning.
- **Proved coefficient bound.** `su2_coefficient_bound_small_beta` proves,
  for `SU2SmallBeta N β` and every link `j`,
  `C_{V,j} ≤ ((4β)/4) * b_j / (1 - 3 (4β))` with `b_j = 2 strongD N`.
  The proof uses `|χ| ≤ 1` (`chi_abs_le_one`), the change bound
  `|plaquetteSum ω - plaquetteSum ω'| ≤ strongD N`, the convex bound
  `exp x ≤ 1 + 2x` for `0 ≤ x ≤ 1/2`, a weight ratio `≤ 1 + 2 β D(N)`, a
  conditional-kernel ratio with the same factor, and the balanced flip mean
  `|condFlipMean N β j| ≤ 2 β D(N)`.
- **Named missing hypothesis.** `SU2OrbitCountBound N β` is the geometric
  condition: for every residue class `c`, the weighted count of boundary links
  `∑_{j ∈ c\V} b_j` is at most `10 m³ - 2 m²` with `m = (N+1)/2`. The theorem
  `su2_strong_coupling_conditional` proves
  `DSh (su2CubeData N β) (alphaStarSU2 (4β) (N+1))` from `SU2SmallBeta N β`
  and `SU2OrbitCountBound N β`.
- **Old datum (false orbit count).** The old `su2CubeData N β` puts every
  torus link in one class (`out = Finset.univ`, `classOf = 0`). It does not
  prove `SU2OrbitCountBound N β`; the one-class full-torus sum is far larger
  than `10m³ - 2m²`.
- **New boundary datum.** `lean/GapNext/SU2Boundary.lean` adds
  `su2BoundaryData N β hN`: eight boundary links times eight `Q8` values, 64
  classes, `out = Finset.univ`, `cube = ∅`; interior links are summed out.
  It proves the sharp change constant `boundaryD = 32`, the weight `2 * 32 = 64`,
  and `su2_boundary_orbit_count`: each of the 64 class sums is `≤ 10m³ - 2m²`
  for `N ≥ 3` (`SU2BoundaryLarge N := 3 ≤ N`). At `N = 2` the target is
  `117/4`, with shortfall `64 - 117/4 = 139/4`; Lean proves this in
  `su2_boundary_orbit_target_at_two`, `su2_boundary_orbit_shortfall_at_two`,
  and `su2_boundary_orbit_fails_at_two`.
- **Restated `DSh`.** `su2_boundary_strong_coupling` proves
  `DSh (su2BoundaryData N β hN) (alphaStarSU2 (4β) (N+1))` from
  `SU2SmallBeta N β` and `SU2BoundaryLarge N` alone, with no orbit-count
  hypothesis. Details are in [`report/su2-strong.md`](su2-strong.md).
- **Build.** Success in run
  [51742711783](https://github.com/beli7393/yang-mills-base/actions/runs/51742711783)
  on commit `4675628…`: `lake build` exit 0 in 27.9 s, **8 Lean files,
  2142 lines, `sorry=0`, `admit=0`, `axiom decl=0`**. Earlier runs
  `51739043853`, `51739648963`, `51740316053`, `51741123253`, and `51741926512`
  failed only in proof-script lines of `SU2Boundary.lean`; commits `eac42be`,
  `1338197`, `ef2cae3`, `2a0d5a5`, and `4675628` fixed them. The earlier
  `SU2Strong.lean` build was run `51737411459`.

**What this gives:** the single-link coefficient bound and the 64-class orbit
count are both proved with explicit constants in the small-`β` region for
`N ≥ 3`, so the strong-coupling `DSh` theorem holds for the boundary datum from
`SU2SmallBeta` and `SU2BoundaryLarge` alone.

**What it does not give:** a uniform `K_c ≤ α N_n` for all scales `k` is still
open; the weak-coupling side is untouched; the count fails at `N = 2` with
shortfall `139/4`. No Clay claim.

## Which arm strategy fits Lean first

The three strategies in `arm-notes.md` are:

- **OpenAI 1:** gauge-invariant multiscale RG with a convergent polymer
  expansion uniform in `k`.
- **OpenAI 2:** block Dobrushin / strong mixing after blocking.
- **OpenAI 3:** transfer matrix or correlation decay with a susceptibility
  margin.
- **Gemini 1:** character expansion / strong-coupling cluster expansion with
  analyticity and polymer decay uniform in `β_k, n_k` for `β_k ≤ β_c`.
- **Gemini 2:** logarithmic Sobolev inequality with volume-uniform constant.
- **Gemini 3:** RG block-spin contraction of the effective Hamiltonian.

**Lean first: Gemini 1, the character/cluster expansion route.** It is finite
and combinatorial: the SU(2) character expansion writes the finite partition
function as a polymer gas on the torus, and the existing algebraic lemma
`strong_coupling_DSh` already isolates the coefficient and orbit-count part.
The next Lean target is a finite polymer-gas bound that proves the two
hypotheses of `su2_strong_coupling_DSh` for strong coupling. OpenAI 2 (block
Dobrushin) is the second candidate because it can be phrased with finite
conditional kernels like `condKernel`; it needs a block-level influence bound.
The transfer-matrix and log-Sobolev routes need more spectral analysis and
remain later Lean targets.

## Honest verdict

- **Solid:** the finite-volume SU(2) Wilson Gibbs specification, its finite
  partition function, its single-link conditional kernels, the deterministic
  budget-to-class-sum step, and the strong-coupling algebraic implication.
- **Open:** the uniform class-average bound `K_c ≤ α N_n` for the actual SU(2)
  Wilson measure. It is only stated (`SU2DSh`, `SU2UniformBound`) and reduced
  to class budgets; it is not proved at weak coupling or uniformly in `k`.
- **Proved only at strong coupling:** the single-link influence bound
  `C_{V,j} ≤ (β_W/4) b_j/(1−3β_W)` in the explicit small-`β` region
  `0 ≤ β ∧ β * 32(N+1)^4 ≤ 1/2`, and the 64-class boundary orbit count for
  `N ≥ 3` (`boundaryD = 32`, class weight `64`, target `10m³−2m²`). The old
  one-class datum has no orbit count; the new boundary datum has no leftover
  orbit hypothesis, but needs `N ≥ 3`, and fails at `N = 2` with shortfall
  `139/4`. The present model uses the eight-element quaternion approximation
  `Q8`, not the full Haar SU(2) group.
- The restricted model, the `blowupTuning` refutation, and the conditional
  theorem `oneCubeEstimate_of_wilson_tuning` remain in place. No Clay claim.
