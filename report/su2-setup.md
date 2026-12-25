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
- **Open:** the two analytic hypotheses of `su2_strong_coupling_DSh` for the
  actual SU(2) Gibbs measure (the single-link influence bound and the orbit
  count). The present model uses the eight-element quaternion approximation
  `Q8`, not the full Haar SU(2) group.
- The restricted model, the `blowupTuning` refutation, and the conditional
  theorem `oneCubeEstimate_of_wilson_tuning` remain in place. No Clay claim.
