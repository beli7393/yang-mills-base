import GapNext.SU2Setup

/-!
# Strong-coupling cluster-expansion hypotheses for the finite SU(2) setup

This file proves the single-link coefficient bound for the finite-volume SU(2)
Wilson model in a small-`β` region with an explicit numeric bound. The orbit
count needs the geometry of the cube boundary, which the present cube datum
does not encode; it is kept as the named hypothesis `SU2OrbitCountBound`.
-/

namespace YangMillsGapNext

open scoped BigOperators

noncomputable section

/-- The crude bound `D(N) = 32 (N+1)^4` for the change of the summed plaquette
term when one link value changes. It counts all `16 (N+1)^4` ordered plaquette
terms and uses `|chi| ≤ 1`. -/
def strongD (N : ℕ) : ℝ :=
  32 * ((N : ℝ) + 1) ^ 4

lemma strongD_nonneg (N : ℕ) : 0 ≤ strongD N := by
  unfold strongD
  positivity

lemma strongD_ge_32 (N : ℕ) : 32 ≤ strongD N := by
  unfold strongD
  have hbase : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have hN : (0 : ℝ) ≤ N := by positivity
    linarith
  have hpow : (1 : ℝ) ^ 4 ≤ ((N : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hbase 4
  have hpow' : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 4 := by simpa using hpow
  nlinarith

/-- The explicit small-`β` region: `0 ≤ β` and `β * D(N) ≤ 1/2`. -/
def SU2SmallBeta (N : ℕ) (β : ℝ) : Prop :=
  0 ≤ β ∧ β * strongD N ≤ 1 / 2

/-- The Wilson character has absolute value at most `1`. -/
lemma chi_abs_le_one (x : SU2) : |SU2.chi x| ≤ 1 := by
  unfold SU2.chi
  have h1 : x.a ^ 2 ≤ 1 := by
    nlinarith [x.hnorm, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  rw [abs_le]
  constructor <;>
    nlinarith [h1, sq_nonneg (x.a - 1), sq_nonneg (x.a + 1)]

/-- Changing both link configurations can change `plaquetteSum` by at most
`strongD N`. -/
lemma abs_plaquetteSum_sub_le (N : ℕ) (ω ω' : Config N) :
    |plaquetteSum ω - plaquetteSum ω'| ≤ strongD N := by
  let f : Config N → Point N → Fin 4 → Fin 4 → ℝ :=
    fun η x μ ν => SU2.chi (plaquette η x μ ν)
  have hsub : plaquetteSum ω - plaquetteSum ω' =
      ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (f ω x μ ν - f ω' x μ ν) := by
    simp only [plaquetteSum, f, ← Finset.sum_sub_distrib]
  rw [hsub]
  calc
    |∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4, (f ω x μ ν - f ω' x μ ν)|
        ≤ ∑ x : Point N,
            |∑ μ : Fin 4, ∑ ν : Fin 4, (f ω x μ ν - f ω' x μ ν)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Point N, ∑ μ : Fin 4,
            |∑ ν : Fin 4, (f ω x μ ν - f ω' x μ ν)| := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
            |f ω x μ ν - f ω' x μ ν| := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          refine Finset.sum_le_sum (fun μ _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4, (2 : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          refine Finset.sum_le_sum (fun μ _ => ?_)
          refine Finset.sum_le_sum (fun ν _ => ?_)
          dsimp [f]
          have hA := chi_abs_le_one (plaquette ω x μ ν)
          have hB := chi_abs_le_one (plaquette ω' x μ ν)
          rw [abs_le] at hA hB ⊢
          constructor <;> linarith
    _ = strongD N := by
          simp [Point, strongD]
          ring

/-- For `0 ≤ x ≤ 1/2`, `exp x ≤ 1 + 2 x`. -/
lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hneg : 1 + (-x) ≤ Real.exp (-x) := by
    simpa [add_comm] using Real.add_one_le_exp (-x)
  have h1 : Real.exp x * (1 - x) ≤ 1 := by
    calc
      Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos x))
      _ = Real.exp (x + -x) := by rw [Real.exp_add]
      _ = 1 := by norm_num
  have hpos : 0 < 1 - x := by linarith
  have hdiv : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    exact h1
  have hbound : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact hdiv.trans hbound

/-- At small `β`, any two Gibbs weights are within the factor
`1 + 2 β D(N)`. -/
lemma weight_ratio_le (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β)
    (ω ω' : Config N) :
    weight N β ω ≤ (1 + 2 * (β * strongD N)) * weight N β ω' := by
  rcases hβ with ⟨hβ0, hβD⟩
  have hdiff := abs_plaquetteSum_sub_le N ω ω'
  have hS : plaquetteSum ω ≤ plaquetteSum ω' + strongD N := by
    have h2 := (abs_le.mp hdiff).2
    linarith
  have hmul : β * plaquetteSum ω ≤
      β * plaquetteSum ω' + β * strongD N := by
    have h := mul_le_mul_of_nonneg_left hS hβ0
    nlinarith
  have hx0 : 0 ≤ β * strongD N := mul_nonneg hβ0 (strongD_nonneg N)
  have hexpD := exp_le_one_add_two_mul hx0 hβD
  have hpos : 0 < Real.exp (β * plaquetteSum ω') := Real.exp_pos _
  unfold weight
  calc
    Real.exp (β * plaquetteSum ω)
        ≤ Real.exp (β * plaquetteSum ω' + β * strongD N) :=
          Real.exp_le_exp.mpr hmul
    _ = Real.exp (β * plaquetteSum ω') * Real.exp (β * strongD N) := by
          rw [Real.exp_add]
    _ ≤ Real.exp (β * plaquetteSum ω') * (1 + 2 * (β * strongD N)) :=
          mul_le_mul_of_nonneg_left hexpD (le_of_lt (Real.exp_pos _))
    _ = (1 + 2 * (β * strongD N)) * Real.exp (β * plaquetteSum ω') := by
          ring

/-- At small `β`, any two conditional-kernel values are within the factor
`1 + 2 β D(N)`. -/
lemma condKernel_ratio_le (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β)
    (j : LinkIdx N) (ω : Config N) (g h : Fin 8) :
    condKernel N β j ω g ≤
      (1 + 2 * (β * strongD N)) * condKernel N β j ω h := by
  have hw := weight_ratio_le N β hβ
    (Function.update ω j g) (Function.update ω j h)
  have hden : 0 < condPartition N β j ω := condPartition_pos N β j ω
  have hinv : 0 ≤ (condPartition N β j ω)⁻¹ :=
    inv_nonneg.mpr (le_of_lt hden)
  unfold condKernel
  calc
    weight N β (Function.update ω j g) / condPartition N β j ω
        = weight N β (Function.update ω j g) * (condPartition N β j ω)⁻¹ := by
          rw [div_eq_mul_inv]
    _ ≤ ((1 + 2 * (β * strongD N)) * weight N β (Function.update ω j h)) *
          (condPartition N β j ω)⁻¹ :=
          mul_le_mul_of_nonneg_right hw hinv
    _ = (1 + 2 * (β * strongD N)) *
          (weight N β (Function.update ω j h) / condPartition N β j ω) := by
          rw [div_eq_mul_inv]
          ring

/-- The balanced positive-value set. -/
def flipPos : Finset (Fin 8) :=
  Finset.univ.filter (fun g : Fin 8 => g.val < 4)

/-- The balanced negative-value set. -/
def flipNeg : Finset (Fin 8) :=
  Finset.univ.filter (fun g : Fin 8 => ¬ g.val < 4)

lemma flipPos_card : flipPos.card = 4 := by decide

lemma flipNeg_card : flipNeg.card = 4 := by decide

/-- At small `β`, the absolute conditional flip mean is at most
`2 β D(N)`. -/
lemma abs_condFlipMean_le (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β)
    (j : LinkIdx N) :
    |condFlipMean N β j| ≤ 2 * (β * strongD N) := by
  rcases hβ with ⟨hβ0, hβD⟩
  let K : ℝ := 1 + 2 * (β * strongD N)
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have hx : 0 ≤ β * strongD N := mul_nonneg hβ0 (strongD_nonneg N)
    linarith
  let w : Fin 8 → ℝ := fun g => condKernel N β j (trivialConfig N) g
  let P : ℝ := ∑ g ∈ flipPos, w g
  let Q : ℝ := ∑ g ∈ flipNeg, w g
  have hw_nonneg : ∀ g, 0 ≤ w g := fun g => condKernel_nonneg N β j
    (trivialConfig N) g
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun g _ => hw_nonneg g)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun g _ => hw_nonneg g)
  have hsplit : (∑ g ∈ flipPos, w g) + (∑ g ∈ flipNeg, w g) =
      ∑ g : Fin 8, w g := by
    dsimp [flipPos, flipNeg]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hPQ : P + Q = 1 := by
    have h := hsplit
    have h1 : (∑ g : Fin 8, w g) = 1 := condKernel_sum_one N β j (trivialConfig N)
    dsimp [P, Q, w]
    linarith
  have hratio : ∀ g h : Fin 8,
      w g ≤ K * w h := by
    intro g h
    exact condKernel_ratio_le N β ⟨hβ0, hβD⟩ j (trivialConfig N) g h
  have hP_le_KQ : P ≤ K * Q := by
    have heach : ∀ g ∈ flipPos, (flipNeg.card : ℝ) * w g ≤ K * Q := by
      intro g hg
      have hsum : (∑ h ∈ flipNeg, w g) ≤ ∑ h ∈ flipNeg, K * w h :=
        Finset.sum_le_sum (fun h _ => hratio g h)
      rw [Finset.sum_const, flipNeg_card] at hsum
      have hright : (∑ h ∈ flipNeg, K * w h) = K * Q := by
        dsimp [Q]
        rw [Finset.mul_sum]
      have hleft : (flipNeg.card : ℝ) * w g = (4 : ℝ) * w g := by
        rw [flipNeg_card]
        norm_num
      rw [hleft]
      rw [hright] at hsum
      simpa [nsmul_eq_mul] using hsum
    have hsumP := Finset.sum_le_sum heach
    have hleft : (∑ g ∈ flipPos, (flipNeg.card : ℝ) * w g) =
        (flipNeg.card : ℝ) * P := by
      dsimp [P]
      rw [Finset.mul_sum]
    have hright : (∑ g ∈ flipPos, K * Q) = (flipPos.card : ℝ) * (K * Q) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hleft, hright, flipNeg_card, flipPos_card] at hsumP
    norm_num at hsumP
    linarith
  have hQ_le_KP : Q ≤ K * P := by
    have heach : ∀ g ∈ flipNeg, (flipPos.card : ℝ) * w g ≤ K * P := by
      intro g hg
      have hsum : (∑ h ∈ flipPos, w g) ≤ ∑ h ∈ flipPos, K * w h :=
        Finset.sum_le_sum (fun h _ => hratio g h)
      rw [Finset.sum_const, flipPos_card] at hsum
      have hright : (∑ h ∈ flipPos, K * w h) = K * P := by
        dsimp [P]
        rw [Finset.mul_sum]
      have hleft : (flipPos.card : ℝ) * w g = (4 : ℝ) * w g := by
        rw [flipPos_card]
        norm_num
      rw [hleft]
      rw [hright] at hsum
      simpa [nsmul_eq_mul] using hsum
    have hsumQ := Finset.sum_le_sum heach
    have hleft : (∑ g ∈ flipNeg, (flipPos.card : ℝ) * w g) =
        (flipPos.card : ℝ) * Q := by
      dsimp [Q]
      rw [Finset.mul_sum]
    have hright : (∑ g ∈ flipNeg, K * P) = (flipNeg.card : ℝ) * (K * P) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hleft, hright, flipPos_card, flipNeg_card] at hsumQ
    norm_num at hsumQ
    linarith
  have hmean : condFlipMean N β j = P - Q := by
    have hval_pos : ∀ g ∈ flipPos, flipObs g = 1 := by
      intro g hg
      unfold flipObs
      simp only [flipPos, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp [hg]
    have hval_neg : ∀ g ∈ flipNeg, flipObs g = -1 := by
      intro g hg
      unfold flipObs
      simp only [flipNeg, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have : ¬ g.val < 4 := hg
      simp [this]
    have hsum_flip : (∑ g : Fin 8, w g * flipObs g) = P - Q := by
      have hsplitw : (∑ g ∈ flipPos, w g * flipObs g) +
          (∑ g ∈ flipNeg, w g * flipObs g) = ∑ g : Fin 8, w g * flipObs g := by
        dsimp [flipPos, flipNeg]
        rw [Finset.sum_filter_add_sum_filter_not]
      have hpos : (∑ g ∈ flipPos, w g * flipObs g) = P := by
        dsimp [P]
        refine Finset.sum_congr rfl ?_
        intro g hg
        rw [hval_pos g hg, mul_one]
      have hneg : (∑ g ∈ flipNeg, w g * flipObs g) = -Q := by
        dsimp [Q]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro g hg
        rw [hval_neg g hg]
        ring
      rw [hpos, hneg] at hsplitw
      linarith
    dsimp [condFlipMean, w]
    exact hsum_flip
  have hbound : |P - Q| ≤ K - 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [hmean]
  have hKm1 : K - 1 = 2 * (β * strongD N) := by
    dsimp [K]; ring
  rw [← hKm1]
  exact hbound

/-- **Coefficient bound at small `β`.** With the explicit condition
`β * strongD N ≤ 1/2` and `β ≥ 0`, the finite SU(2) coefficient satisfies
`C_{V,j} ≤ β * b j / (1 - 12 β)` with `b j = 2 strongD N` and `βW = 4β`. -/
theorem su2_coefficient_bound_small_beta (N : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta N β) (j : LinkIdx N) :
    (su2CubeData N β).C j ≤
      ((4 * β) / 4) * (2 * strongD N) / (1 - 3 * (4 * β)) := by
  rcases hβ with ⟨hβ0, hβD⟩
  have hD32 := strongD_ge_32 N
  have hβsmall : 12 * β < 1 := by nlinarith
  have hden : 0 < 1 - 12 * β := by linarith
  have hdenle : 1 - 12 * β ≤ 1 := by linarith
  have hcoef := abs_condFlipMean_le N β ⟨hβ0, hβD⟩ j
  have hC : (su2CubeData N β).C j = |condFlipMean N β j| := by
    simp [su2CubeData, su2Influence]
  rw [hC]
  calc
    |condFlipMean N β j| ≤ 2 * (β * strongD N) := hcoef
    _ = β * (2 * strongD N) := by ring
    _ = (β * (2 * strongD N) / (1 - 12 * β)) * (1 - 12 * β) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hden)]
    _ ≤ β * (2 * strongD N) / (1 - 12 * β) := by
          have hx0 : 0 ≤ β * (2 * strongD N) / (1 - 12 * β) := by
            positivity
          nlinarith
    _ = ((4 * β) / 4) * (2 * strongD N) / (1 - 3 * (4 * β)) := by
          have hden4 : (1 - 3 * (4 * β)) ≠ 0 := by linarith
          field_simp [hden.ne', hden4]
          ring

/-- The missing geometric condition: the number of boundary links in each
residue class, weighted by `b j = 2 strongD N`, is at most
`10 m³ - 2 m²` with `m = (N+1)/2`. The current `su2CubeData` puts all torus
links in one class, so it does not prove this condition. -/
def SU2OrbitCountBound (N : ℕ) (β : ℝ) : Prop :=
  ∀ c : Fin 64,
    (∑ j ∈ (su2CubeData N β).out.filter
      (fun j => (su2CubeData N β).classOf j = c), (2 * strongD N : ℝ)) ≤
      10 * (((N + 1 : ℕ) : ℝ) / 2) ^ 3 -
        2 * (((N + 1 : ℕ) : ℝ) / 2) ^ 2

/-- **Conditional strong-coupling theorem.** In the explicit small-`β` region
and under the named orbit-count condition `SU2OrbitCountBound N β`, the finite
SU(2) cube datum satisfies `D(N+1, alphaStarSU2)` with `βW = 4 β`. -/
theorem su2_strong_coupling_conditional (N : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta N β) (horbit : SU2OrbitCountBound N β) :
    DSh (su2CubeData N β) (alphaStarSU2 (4 * β) (N + 1)) := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβD : β * strongD N ≤ 1 / 2 := hβ.2
  have hD32 := strongD_ge_32 N
  have hβsmall : 12 * β < 1 := by nlinarith
  have hβW0 : 0 ≤ 4 * β := by positivity
  have hβ3 : 3 * (4 * β) < 1 := by linarith
  have hn : 0 < N + 1 := Nat.succ_pos N
  exact strong_coupling_DSh hβW0 hβ3 hn (su2CubeData N β)
    (fun _ => 2 * strongD N)
    (fun j _ => su2_coefficient_bound_small_beta N β ⟨hβ0, hβD⟩ j)
    horbit

end

end YangMillsGapNext
