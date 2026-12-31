import GapNext.OneCube
import Mathlib.Algebra.BigOperators.Field

/-!
# The one-link averaged Dobrushin bound (`UniformAverageStep`)

This file states the one-link averaged Dobrushin bound for the SU(2) Wilson
Gibbs specification in the formal set-up of `GapNext.OneCube`, and proves an
elementary one-link (finite-state) total-variation estimate.

The analytic bound for the actual 4D SU(2) Wilson measure along a continuum
tuning is **not** proved here. The file contains no `sorry`:

* `OneLinkAveragedDobrushin F α ℓ` is the formal target: a per-scale,
  per-boundary-link budget `B_{k,j}` that dominates `C_{V_k,j}` and whose sums
  over each of the 64 residue classes are at most `α * Ntrans (n_k)`, with one
  fixed `α < 1`, one fixed `ℓ > 0`, and `n_k a_k ≤ ℓ`.
* `exists_uniformAverageStep_iff_oneLinkAveragedDobrushin` shows that this
  predicate is equivalent to `∃ P, UniformAverageStep F P` (and hence to
  `OneCubeEstimate F`). It is a formal identity, not a proof of the analytic
  input.
* `gibbs_tv_le` and `oneLink_gibbs_tv_le` give the checked one-link estimate:
  if two finite-state Gibbs weights have action difference at most `D`, their
  total-variation distance is at most `(exp (2D) - 1)/(exp (2D) + 1)`.
  For SU(2), one link lies in 6 plaquettes and each plaquette term moves by at
  most 2 when one neighbour link changes, so the single-link oscillation is at
  most `12 β_W`. The resulting bound grows with `β_W` and is not uniform along
  `β_W → ∞`.
-/

namespace YangMillsGapNext

open Real
open scoped BigOperators

/-! ## Formal target: the one-link averaged Dobrushin bound -/

/-- The data carried by a one-link averaged Dobrushin budget: a nonnegative
budget function for outside links at every scale. -/
structure OneLinkBudget (F : TuningFamily) where
  budget : ∀ k, (F.data k).Link → ℝ
  budget_nonneg : ∀ k j, 0 ≤ budget k j

/-- **One-link averaged Dobrushin bound** (formal target behind
`UniformAverageStep`). There is a budget `budget k j` for each outside link `j`
that dominates the Dobrushin influence `C_{V_k,j}`, and the budget sums over
every residue class `c : Fin 64` are at most `α * Ntrans (n_k)`. One fixed
`α < 1` and one fixed `ℓ > 0` must work for all scales, together with
`n_k a_k ≤ ℓ`.

This is the exact interface consumed by `oneCubeEstimate_of_joint_resampling`.
It is a predicate on `TuningFamily`; the analytic statement for the SU(2)
Wilson Gibbs specification asks that the budget be built from the averaged
single-link conditional-law influence. -/
def OneLinkAveragedDobrushin (F : TuningFamily) (α ℓ : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    ∃ B : OneLinkBudget F,
      (∀ k (j : (F.data k).Link), j ∈ (F.data k).out →
        (F.data k).C j ≤ B.budget k j) ∧
      (∀ k (c : Fin 64),
        (∑ j ∈ (F.data k).out.filter
          (fun j => (F.data k).classOf j = c), B.budget k j) ≤
          α * Ntrans (F.n k)) ∧
      (∀ k, (F.n k : ℝ) * F.a k ≤ ℓ)

/-- The budget of `OneLinkAveragedDobrushin` gives a `JointResamplingPlan` with
`UniformAverageStep`. -/
theorem uniformAverageStep_of_oneLink {F : TuningFamily} {α ℓ : ℝ}
    (h : OneLinkAveragedDobrushin F α ℓ) :
    ∃ P : JointResamplingPlan F, UniformAverageStep F P := by
  rcases h with ⟨hα0, hα1, hℓ, B, hdom, hclass, hscale⟩
  refine ⟨⟨B.budget, B.budget_nonneg, hdom⟩, α, ℓ, hα0, hα1, hℓ, hscale, hclass⟩

/-- The formal target implies `OneCubeEstimate`. -/
theorem oneCubeEstimate_of_oneLinkAveragedDobrushin {F : TuningFamily}
    {α ℓ : ℝ} (h : OneLinkAveragedDobrushin F α ℓ) :
    OneCubeEstimate F := by
  rcases uniformAverageStep_of_oneLink h with ⟨P, hP⟩
  exact oneCubeEstimate_of_joint_resampling F P hP

/-- Conversely, any `UniformAverageStep` gives a one-link averaged Dobrushin
budget with the same `α` and `ℓ`. -/
theorem oneLinkAveragedDobrushin_of_uniformAverageStep {F : TuningFamily}
    {P : JointResamplingPlan F} (h : UniformAverageStep F P) :
    ∃ α ℓ : ℝ, OneLinkAveragedDobrushin F α ℓ := by
  rcases h with ⟨α, ℓ, hα0, hα1, hℓ, hscale, hclass⟩
  exact ⟨α, ℓ, hα0, hα1, hℓ, ⟨P.budget, P.budget_nonneg⟩,
    P.resampling_bound, hclass, hscale⟩

/-- **Formal equivalence.** Existence of a joint resampling plan with
`UniformAverageStep` is equivalent to existence of a one-link averaged
Dobrushin budget. This identifies the exact formal target; it does not prove
that the actual SU(2) Wilson measure admits such a budget. -/
theorem exists_uniformAverageStep_iff_oneLinkAveragedDobrushin
    (F : TuningFamily) :
    (∃ P : JointResamplingPlan F, UniformAverageStep F P) ↔
      ∃ α ℓ : ℝ, OneLinkAveragedDobrushin F α ℓ := by
  constructor
  · rintro ⟨P, hP⟩
    exact oneLinkAveragedDobrushin_of_uniformAverageStep hP
  · rintro ⟨α, ℓ, h⟩
    exact uniformAverageStep_of_oneLink h

/-! ## Checked one-link estimate (finite-state Gibbs kernels) -/

/-- The normalised probability mass of a positive finite weight function. -/
noncomputable def probOf {ι : Type*} [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  w i / ∑ x, w x

/-- Total-variation distance between two finite probability vectors:
`TV(p, q) = (1/2) ∑_i |p_i - q_i|`. This is the norm used for the Dobrushin
influence coefficient. -/
noncomputable def totalVariation {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, |p i - q i|

/-- A pointwise comparison of nonnegative numbers with ratio in `[E⁻¹, E]`
gives `|p - q| ≤ (E - 1)/(E + 1) * (p + q)`. -/
lemma abs_sub_le_of_mul_bounds {p q E : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hE : 1 ≤ E) (hpq : p ≤ E * q) (hqp : q ≤ E * p) :
    |p - q| ≤ (E - 1) / (E + 1) * (p + q) := by
  have hden : 0 < E + 1 := by linarith
  have h1 : p - q ≤ (E - 1) / (E + 1) * (p + q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith [hpq]
  have h2 : q - p ≤ (E - 1) / (E + 1) * (p + q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith [hqp]
  rw [abs_le]
  constructor <;> linarith

/-- Sum of the normalised masses is `1`. -/
lemma probOf_sum {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hs : (∑ x, w x) ≠ 0) : (∑ i, probOf w i) = 1 := by
  unfold probOf
  rw [← Finset.sum_div]
  exact div_self hs

/-- **Checked finite-state Gibbs estimate.** Let `w₀` and `w₁` be positive
weights on a finite state space and suppose their ratio lies between
`exp (-D)` and `exp D` pointwise. Then the normalised Gibbs laws have total
variation at most `(exp (2D) - 1)/(exp (2D) + 1)`.

This is the one-link (single-kernel) estimate used in the report. It is an
elementary density-ratio bound, not the SU(2) averaged class bound. -/
theorem gibbs_tv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w₀ w₁ : ι → ℝ) (hw₀ : ∀ i, 0 < w₀ i) (hw₁ : ∀ i, 0 < w₁ i)
    {D : ℝ} (hD : 0 ≤ D)
    (hmax₁ : ∀ i, w₁ i ≤ Real.exp D * w₀ i)
    (hmax₀ : ∀ i, w₀ i ≤ Real.exp D * w₁ i) :
    totalVariation (probOf w₀) (probOf w₁) ≤
      (Real.exp (2 * D) - 1) / (Real.exp (2 * D) + 1) := by
  have hE : (1 : ℝ) ≤ Real.exp D := Real.one_le_exp hD
  have hEpos : 0 < Real.exp D := Real.exp_pos D
  have hE2 : (1 : ℝ) ≤ Real.exp (2 * D) := by
    apply Real.one_le_exp
    linarith
  have hZ₀ : 0 < ∑ x, w₀ x :=
    Finset.sum_pos (fun i _ => hw₀ i) Finset.univ_nonempty
  have hZ₁ : 0 < ∑ x, w₁ x :=
    Finset.sum_pos (fun i _ => hw₁ i) Finset.univ_nonempty
  have hZ₀ne : (∑ x, w₀ x) ≠ 0 := ne_of_gt hZ₀
  have hZ₁ne : (∑ x, w₁ x) ≠ 0 := ne_of_gt hZ₁
  have hZ₁le : ∑ x, w₁ x ≤ Real.exp D * ∑ x, w₀ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hmax₁ i)
  have hZ₀le : ∑ x, w₀ x ≤ Real.exp D * ∑ x, w₁ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hmax₀ i)
  have hE2eq : Real.exp (2 * D) = Real.exp D * Real.exp D := by
    rw [show 2 * D = D + D by ring, Real.exp_add]
  -- Pointwise bounds `p ≤ exp (2D) q` and `q ≤ exp (2D) p`.
  have hpq : ∀ i, probOf w₀ i ≤ Real.exp (2 * D) * probOf w₁ i := by
    intro i
    unfold probOf
    rw [div_le_iff₀ hZ₀]
    have hprod : w₀ i * (∑ x, w₁ x) ≤
        Real.exp (2 * D) * w₁ i * (∑ x, w₀ x) := by
      have hstep1 : w₀ i * (∑ x, w₁ x) ≤
          (Real.exp D * w₁ i) * (∑ x, w₁ x) :=
        mul_le_mul_of_nonneg_right (hmax₀ i) hZ₁.le
      have hstep2 : (Real.exp D * w₁ i) * (∑ x, w₁ x) ≤
          (Real.exp D * w₁ i) * (Real.exp D * ∑ x, w₀ x) :=
        mul_le_mul_of_nonneg_left hZ₁le
          (mul_nonneg hEpos.le (hw₁ i).le)
      have hstep3 : (Real.exp D * w₁ i) * (Real.exp D * ∑ x, w₀ x) =
          Real.exp (2 * D) * w₁ i * (∑ x, w₀ x) := by
        rw [hE2eq]; ring
      exact (hstep1.trans hstep2).trans_eq hstep3
    have hdiv : w₀ i * (∑ x, w₁ x) / (∑ x, w₁ x) ≤
        (Real.exp (2 * D) * w₁ i * (∑ x, w₀ x)) / (∑ x, w₁ x) :=
      div_le_div_of_nonneg_right hprod hZ₁.le
    have hleft : w₀ i * (∑ x, w₁ x) / (∑ x, w₁ x) = w₀ i := by
      field_simp [hZ₁ne]
    have hright : (Real.exp (2 * D) * w₁ i * (∑ x, w₀ x)) / (∑ x, w₁ x) =
        Real.exp (2 * D) * (w₁ i / (∑ x, w₁ x)) * (∑ x, w₀ x) := by
      field_simp [hZ₁ne]
    rw [hleft, hright] at hdiv
    exact hdiv
  have hqp : ∀ i, probOf w₁ i ≤ Real.exp (2 * D) * probOf w₀ i := by
    intro i
    unfold probOf
    rw [div_le_iff₀ hZ₁]
    have hprod : w₁ i * (∑ x, w₀ x) ≤
        Real.exp (2 * D) * w₀ i * (∑ x, w₁ x) := by
      have hstep1 : w₁ i * (∑ x, w₀ x) ≤
          (Real.exp D * w₀ i) * (∑ x, w₀ x) :=
        mul_le_mul_of_nonneg_right (hmax₁ i) hZ₀.le
      have hstep2 : (Real.exp D * w₀ i) * (∑ x, w₀ x) ≤
          (Real.exp D * w₀ i) * (Real.exp D * ∑ x, w₁ x) :=
        mul_le_mul_of_nonneg_left hZ₀le
          (mul_nonneg hEpos.le (hw₀ i).le)
      have hstep3 : (Real.exp D * w₀ i) * (Real.exp D * ∑ x, w₁ x) =
          Real.exp (2 * D) * w₀ i * (∑ x, w₁ x) := by
        rw [hE2eq]; ring
      exact (hstep1.trans hstep2).trans_eq hstep3
    have hdiv : w₁ i * (∑ x, w₀ x) / (∑ x, w₀ x) ≤
        (Real.exp (2 * D) * w₀ i * (∑ x, w₁ x)) / (∑ x, w₀ x) :=
      div_le_div_of_nonneg_right hprod hZ₀.le
    have hleft : w₁ i * (∑ x, w₀ x) / (∑ x, w₀ x) = w₁ i := by
      field_simp [hZ₀ne]
    have hright : (Real.exp (2 * D) * w₀ i * (∑ x, w₁ x)) / (∑ x, w₀ x) =
        Real.exp (2 * D) * (w₀ i / (∑ x, w₀ x)) * (∑ x, w₁ x) := by
      field_simp [hZ₀ne]
    rw [hleft, hright] at hdiv
    exact hdiv
  have hpoint : ∀ i, |probOf w₀ i - probOf w₁ i| ≤
      (Real.exp (2 * D) - 1) / (Real.exp (2 * D) + 1) *
        (probOf w₀ i + probOf w₁ i) := by
    intro i
    have hp0 : 0 ≤ probOf w₀ i := div_nonneg (hw₀ i).le hZ₀.le
    have hq0 : 0 ≤ probOf w₁ i := div_nonneg (hw₁ i).le hZ₁.le
    exact abs_sub_le_of_mul_bounds hp0 hq0 hE2 (hpq i) (hqp i)
  have hsum : ∑ i, |probOf w₀ i - probOf w₁ i| ≤
      (Real.exp (2 * D) - 1) / (Real.exp (2 * D) + 1) *
        ∑ i, (probOf w₀ i + probOf w₁ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hpoint i)
  have hsum_mass : ∑ i, (probOf w₀ i + probOf w₁ i) = 2 := by
    rw [Finset.sum_add_distrib, probOf_sum w₀ hZ₀ne, probOf_sum w₁ hZ₁ne]
    norm_num
  unfold totalVariation
  rw [hsum_mass] at hsum
  linarith

/-- **Checked one-link Wilson estimate.** If the single-link action changes by
at most `D ≥ 0` when one neighbouring link changes, the conditional Gibbs laws
of the link have total-variation distance at most
`(exp (2D) - 1)/(exp (2D) + 1)`.

For the 4D SU(2) Wilson action a link meets 6 plaquettes and each plaquette
term `1 - (1/2) Re tr U_p` lies in `[0, 2]`, so one neighbour link changes the
single-link action by at most `D = 12 β_W`. The resulting bound grows with
`β_W`; it is not uniform as `β_W → ∞`. -/
theorem oneLink_gibbs_tv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (S₀ S₁ : ι → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hS : ∀ i, |S₀ i - S₁ i| ≤ D) :
    totalVariation (probOf (fun i => Real.exp (-S₀ i)))
      (probOf (fun i => Real.exp (-S₁ i))) ≤
      (Real.exp (2 * D) - 1) / (Real.exp (2 * D) + 1) := by
  refine gibbs_tv_le (fun i => Real.exp (-S₀ i)) (fun i => Real.exp (-S₁ i))
    (fun i => Real.exp_pos _) (fun i => Real.exp_pos _) hD ?_ ?_
  · intro i
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hS i)).2
    linarith
  · intro i
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hS i)).1
    linarith

/-- Numerical SU(2) one-link action oscillation in 4D:
`6 plaquettes × 2 variation = 12`, multiplied by the coupling `β_W`. -/
noncomputable def su2OneLinkOscillation (βW : ℝ) : ℝ := 12 * βW

/-- **Checked SU(2) one-link bound (conditional on the action oscillation
hypothesis).** If changing one neighbouring link changes the SU(2) single-link
action by at most `su2OneLinkOscillation βW = 12 βW`, the single-link
conditional laws differ in total variation by at most
`(exp (24 β_W) - 1)/(exp (24 β_W) + 1)`. -/
theorem su2_oneLink_tv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (S₀ S₁ : ι → ℝ) {βW : ℝ} (hβW : 0 ≤ βW)
    (hS : ∀ i, |S₀ i - S₁ i| ≤ su2OneLinkOscillation βW) :
    totalVariation (probOf (fun i => Real.exp (-S₀ i)))
      (probOf (fun i => Real.exp (-S₁ i))) ≤
      (Real.exp (24 * βW) - 1) / (Real.exp (24 * βW) + 1) := by
  have hD : 0 ≤ su2OneLinkOscillation βW := by
    unfold su2OneLinkOscillation
    positivity
  have h := oneLink_gibbs_tv_le S₀ S₁ hD hS
  have heq : 2 * su2OneLinkOscillation βW = 24 * βW := by
    unfold su2OneLinkOscillation
    ring
  rwa [heq] at h

end YangMillsGapNext
