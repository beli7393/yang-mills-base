# Continuous-Haar SU(2) one-link total-variation bound

Date: 2026-12-31. Status: **not proved**. This note states the one-link bound
for normalized Haar measure on `SU(2)` itself, marks each step, names the exact
gap, and records whether it composes with the cube comparison T5 of
[uniform-average-step.md](uniform-average-step.md).

## 1. Statement on `SU(2)`

Let `e` be one lattice link and let `η` be the configuration of the
neighbouring links (the other links in the 6 plaquettes that contain `e`). Let
`b = β_W ≥ 0` (Hexagon coupling `β = β_W / 4`) and let

```text
S_b(U_e, η) = b ∑_{p ∋ e} (1 - (1/2) Re tr U_p)
```

be the one-link Wilson action. Give `SU(2)` its normalized Haar probability
measure `dU` (total mass 1). The one-link conditional Gibbs law is the
probability measure on `SU(2)`

```text
μ_{e,η}(dU) = p_η(U) dU,
p_η(U) = exp(-S_b(U, η)) / Z_{e,η}(b),
Z_{e,η}(b) = ∫_{SU(2)} exp(-S_b(U, η)) dU > 0.
```

The influence norm is total variation, the same norm as in
[uniform-average-step.md](uniform-average-step.md):

```text
TV(μ_{e,η}, μ_{e,η'})
  = sup_{|f| ≤ 1} |∫_{SU(2)} f d(μ_{e,η} - μ_{e,η'})|
  = (1/2) ∫_{SU(2)} |p_η(U) - p_{η'}(U)| dU.
```

The one-link Haar bound is: for every pair `η, η'` that agree outside one link
`j` and differ only at `j`,

```text
TV(μ_{e,η}, μ_{e,η'}) ≤ (exp(24 β_W) - 1)/(exp(24 β_W) + 1)
                         = tanh(12 β_W).
```

The averaged version keeps the same interface and constants as
`OneLinkAveragedDobrushin` in
[uniform-average-step.md](uniform-average-step.md): one fixed `α ∈ (0, 1)`
and one fixed `ℓ > 0`, a nonnegative budget `B_{k,j}` dominating the cube
influence `C_{V_k,j}`, class sums at most `α N_{n_k}` with `N_n = (n/2)^4`, and
`n_k a_k ≤ ℓ`, for all scales `k` with `a_k → 0` and `β_W,k → ∞`. The constants
`α, ℓ` must not depend on `a_k`, `β_W,k` or `n_k`.

### Difference from the proved finite-state estimate

`oneLink_gibbs_tv_le` in `lean/GapNext/UniformAverage.lean` is for a finite
state space `ι` (`[Fintype ι]`): the Haar integral is replaced by a finite sum
`∑ i, …`, and `probOf` normalizes by a finite sum. The Haar statement replaces
the finite state space by the compact Lie group `SU(2)` with normalized Haar
measure, replaces the finite sum by an integral over `SU(2)`, and needs
measurability, integrability and positivity of the partition function
`Z_{e,η}(b)`. The algebraic core (pointwise density-ratio bound) is the same;
the finite-state Lean proof cannot be applied directly because `SU(2)` is not a
finite type.

## 2. Proof sketch, step by step

| Step | Statement | Status | Evidence / gap |
|---|---|---|---|
| H1 | Define normalized Haar measure on `SU(2)`, the one-link Gibbs density `p_η`, and the total-variation distance on `SU(2)` as above. | **Unproven in Lean; standard analysis (unrefereed here)** | No `SU(2)` Haar Gibbs kernel is built in this repository. Mathlib's measure theory is not used for `SU(2)` here. |
| H2 | Action oscillation: changing one neighbour link `j` changes at most the plaquettes containing `e` and `j`. A link lies in 6 plaquettes in 4D, and each term `1 - (1/2) Re tr U_p` lies in `[0, 2]`, so `|S_b(U, η) - S_b(U, η')| ≤ 6 · 2 · b = 12 β_W`. | **Proven on paper; not checked in Lean** | The count `6 · 2 = 12` is elementary; the finite-state conditional version `su2_oneLink_tv_le` in `UniformAverage.lean` assumes this oscillation bound. |
| H3 | Pointwise density ratio: for `D = 12 β_W` and every `U ∈ SU(2)`, the unnormalised densities satisfy `exp(-D) ≤ exp(-S_b(U,η)) / exp(-S_b(U,η')) ≤ exp(D)`, because the exponent difference is at most `D` in absolute value by H2. | **Proven on paper; not checked in Lean for Haar** | This is the real-inequality core; the finite-state analogue is checked by `gibbs_tv_le` with `w_i = exp(-S_i)` and the same `D`. |
| H4 | Continuous total-variation estimate: if two probability measures on a measurable space have densities `p, q` with respect to one measure `ν` such that `exp(-D) ≤ q/p ≤ exp(D)` `ν`-almost everywhere, then `TV(p, q) ≤ (exp(2D) - 1)/(exp(2D) + 1)`. For `D = 12 β_W` this gives `tanh(12 β_W)`. | **Unproven in Lean; standard measure-theory estimate (unrefereed here)** | The finite-state version is `gibbs_tv_le` (no `sorry`). For Haar, the proof is the same pointwise bound `|p - q| ≤ C (p + q)` with `C = (e^{2D}-1)/(e^{2D}+1)` after comparing `p/q` and `q/p`, then integrate over `SU(2)` and use `∫ p = ∫ q = 1`. Exact missing Lean step: a measure-theoretic version of `gibbs_tv_le` using `MeasureTheory` integrals and `∫ |p - q|`. |
| H5 | Uniform averaged class bound: build `B_{k,j}` from the one-link Haar influences and prove for every class `c` that `∑_{j∈c\V_k} C_{V_k,j} ≤ α N_{n_k}` with one fixed `α < 1`, uniform as `β_W,k → ∞`. | **Unproven** | Even the proven one-link estimate has right-hand side `tanh(12 β_W) → 1` as `β_W → ∞`; it cannot yield a fixed `α < 1` at all scales. The cube influence `C_{V_k,j}` is not bounded by a single-link kernel alone; see T5 in [uniform-average-step.md](uniform-average-step.md). |
| H6 | Scale control `n_k a_k ≤ ℓ` for the actual tuning. | **Unproven as a consequence of `IsWilsonTuning`; refutation proved in Lean** | `blowupTuning_not_exists_uniformAverageStep` in `OneCube.lean` shows it does not follow from `IsWilsonTuning` alone. It remains an explicit hypothesis of `OneLinkAveragedDobrushin`. |

### Exact gap named

The precise missing Lean work is:

1. a Lean construction of normalized Haar probability measure on `SU(2)`, the
   one-link Wilson action as a function on `SU(2)`, and the normalizing
   integral `Z_{e,η}(b) > 0`;
2. a measure-theoretic total-variation lemma: for measures with densities
   `p, q` satisfying `exp(-D) ≤ q/p ≤ exp(D)` almost everywhere,
   `(1/2) ∫ |p - q| ≤ (exp(2D) - 1)/(exp(2D) + 1)` (the finite-state `gibbs_tv_le`
   does not cover the integral);
3. the SU(2) plaquette count `|ΔS_b| ≤ 12 β_W` in Lean.

Steps H1--H3 and maybe H4 are standard on paper, but none of them is
machine-checked here for `SU(2)`. The project must not call the Haar bound
proved.

## 3. Does it compose with the cube comparison T5?

No. The Haar bound only controls the conditional law of one link when one
neighbouring link changes; its best available right-hand side is
`tanh(12 β_W)`, which goes to `1` as `β_W → ∞`, so it gives no fixed
`α < 1` uniform in the tuning. It also does not give `C_{V_k,j}` for the whole
cube: T5 needs a comparison over links inside `V_k` (chains or paths through
the cube), and a single-link kernel does not control that. The paper itself
states that single-line conditional-law bounds alone are no better than
`e^{-b/1280}` and cannot give `(D)` along the tuning (Prop. 77, p. 41).
Therefore H4 does not close T5 and hence does not close `UniformAverageStep`
or `OneCubeEstimate`.

## 4. Verdict and next sub-lemma

- **Proved in Lean:** only the finite-state estimate already recorded in
  [uniform-average-step.md](uniform-average-step.md) (`gibbs_tv_le`,
  `oneLink_gibbs_tv_le`, `su2_oneLink_tv_le`, no `sorry`). No new Lean theorem
  was added for the Haar integral.
- **Not proved:** the continuous-Haar SU(2) one-link bound (H1--H4) and the
  uniform averaged bound (H5--H6).
- **Next sub-lemma:** formalise the Haar Gibbs kernel and the measure-theoretic
  density-ratio total-variation lemma (H1, H4), or bypass H4 by proving the
  cube comparison T5 directly with joint transverse-link resampling as in the
  paper (pp. 40--41).
