import GapNext.SU2Strong

/-!
# Boundary-only SU(2) cube datum and its orbit count

This file builds a boundary-only datum with 64 classes: eight boundary links
times eight `Q8` values. Interior links are not in the datum. It proves the
sharp one-link change bound `32`, the coefficient bound in the small-`β`
region, and the orbit count. The orbit count holds for cube side `n = N + 1`
with `N ≥ 3`; at `N = 2` it fails with the explicit shortfall `139/4`.
-/

namespace YangMillsGapNext

open scoped BigOperators

noncomputable section

/-- Sharper one-link change constant: changing one link touches at most `16`
ordered plaquette terms, and each character changes by at most `2`. -/
def boundaryD : ℝ := 32

lemma boundaryD_nonneg : 0 ≤ boundaryD := by
  norm_num [boundaryD]

lemma boundaryD_le_strongD (N : ℕ) : boundaryD ≤ strongD N := by
  have h : boundaryD = (32 : ℝ) := rfl
  rw [h]
  exact strongD_ge_32 N

lemma beta_boundaryD_le (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β) :
    β * boundaryD ≤ 1 / 2 := by
  have hβ0 : 0 ≤ β := hβ.1
  have hmul : β * boundaryD ≤ β * strongD N :=
    mul_le_mul_of_nonneg_left (boundaryD_le_strongD N) hβ0
  exact hmul.trans hβ.2

/-! ## The sharp one-link change bound -/

/-- If a link `j` is not one of the four links of the plaquette, changing the
value at `j` does not change the plaquette. -/
lemma plaquette_update_eq_of_not_eq {N : ℕ} (ω : Config N) (j : LinkIdx N)
    (g h : Fin 8) (x : Point N) (μ ν : Fin 4)
    (h1 : (x, μ) ≠ j) (h2 : (shift x μ, ν) ≠ j)
    (h3 : (shift x ν, μ) ≠ j) (h4 : (x, ν) ≠ j) :
    plaquette (Function.update ω j g) x μ ν =
      plaquette (Function.update ω j h) x μ ν := by
  unfold plaquette linkVal
  have e1 : (Function.update ω j g) (x, μ) =
      (Function.update ω j h) (x, μ) := by
    simp [Function.update, h1]
  have e2 : (Function.update ω j g) (shift x μ, ν) =
      (Function.update ω j h) (shift x μ, ν) := by
    simp [Function.update, h2]
  have e3 : (Function.update ω j g) (shift x ν, μ) =
      (Function.update ω j h) (shift x ν, μ) := by
    simp [Function.update, h3]
  have e4 : (Function.update ω j g) (x, ν) =
      (Function.update ω j h) (x, ν) := by
    simp [Function.update, h4]
  rw [e1, e2, e3, e4]

/-- Shifting a point in one direction is injective. -/
lemma shift_injective {N : ℕ} (μ : Fin 4) :
    Function.Injective (fun x : Point N => shift x μ) := by
  intro x y hxy
  funext i
  by_cases hi : i = μ
  · subst i
    have h : x μ + 1 = y μ + 1 := by
      simpa [shift] using congrFun hxy μ
    exact add_right_cancel h
  · have h : x i = y i := by
      simpa [shift, hi] using congrFun hxy i
    exact h

private lemma sum_const_mul_real {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    (∑ i : ι, c * f i) = c * ∑ i : ι, f i := by
  rw [Finset.mul_sum]

private lemma sum_indicator_eq_card_finset {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, (if p a then (1 : ℝ) else 0)) = ((s.filter p).card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      by_cases h : p a
      · have hnot : a ∉ s.filter p := by
          simp only [Finset.mem_filter]
          exact fun hh => ha hh.1
        rw [Finset.sum_insert ha, Finset.filter_insert, if_pos h, ih, if_pos h,
          Finset.card_insert_of_notMem hnot]
        push_cast
        ring
      · rw [Finset.sum_insert ha, Finset.filter_insert, if_neg h, ih]
        simp [h]

private lemma sum_indicator_le_one_of_injective {α β : Type*} [Fintype α]
    [DecidableEq β] (f : α → β) (hf : Function.Injective f) (y : β) :
    (∑ a : α, (if f a = y then (1 : ℝ) else 0)) ≤ 1 := by
  classical
  have hsum : (∑ a : α, (if f a = y then (1 : ℝ) else 0)) =
      ((Finset.univ.filter (fun a : α => f a = y)).card : ℝ) := by
    simpa using sum_indicator_eq_card_finset (Finset.univ : Finset α)
      (fun a : α => f a = y)
  rw [hsum]
  have hcard : (Finset.univ.filter (fun a : α => f a = y)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hf (ha.trans hb.symm)
  exact_mod_cast hcard

lemma sum_indicator_first_le (N : ℕ) (j : LinkIdx N) :
    (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if (x, μ) = j then (1 : ℝ) else 0)) ≤ 4 := by
  classical
  have hinner : ∀ (x : Point N) (μ : Fin 4),
      (∑ ν : Fin 4, (if (x, μ) = j then (1 : ℝ) else 0)) =
        (if (x, μ) = j then (4 : ℝ) else 0) := by
    intro x μ
    by_cases h : (x, μ) = j <;> simp [h]
  simp_rw [hinner]
  have hprod : (∑ x : Point N, ∑ μ : Fin 4,
      (if (x, μ) = j then (1 : ℝ) else 0)) ≤ 1 := by
    rcases j with ⟨x0, μ0⟩
    have hinner2 : ∀ x : Point N,
        (∑ μ : Fin 4, (if (x, μ) = (x0, μ0) then (1 : ℝ) else 0)) =
          (if x = x0 then (1 : ℝ) else 0) := by
      intro x
      by_cases hx : x = x0
      · subst hx
        simp
      · have hne : ∀ μ : Fin 4, (x, μ) ≠ (x0, μ0) := by
          intro μ hμ
          exact hx (congrArg Prod.fst hμ)
        simp [hne, hx]
    simp_rw [hinner2]
    simp
  calc
    (∑ x : Point N, ∑ μ : Fin 4, (if (x, μ) = j then (4 : ℝ) else 0))
        = ∑ x : Point N, ∑ μ : Fin 4,
            4 * (if (x, μ) = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
            (fun μ _ => ?_))
          split_ifs <;> norm_num
    _ = 4 * (∑ x : Point N, ∑ μ : Fin 4,
            (if (x, μ) = j then (1 : ℝ) else 0)) := by
          simp_rw [sum_const_mul_real]
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 4 := by norm_num

lemma sum_indicator_fourth_le (N : ℕ) (j : LinkIdx N) :
    (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if (x, ν) = j then (1 : ℝ) else 0)) ≤ 4 := by
  classical
  have hinner : ∀ x : Point N,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (if (x, ν) = j then (1 : ℝ) else 0)) =
        4 * (∑ ν : Fin 4, (if (x, ν) = j then (1 : ℝ) else 0)) := by
    intro x
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  simp_rw [sum_const_mul_real]
  have hprod : (∑ x : Point N, ∑ ν : Fin 4,
      (if (x, ν) = j then (1 : ℝ) else 0)) ≤ 1 := by
    rcases j with ⟨x0, μ0⟩
    have hinner2 : ∀ x : Point N,
        (∑ ν : Fin 4, (if (x, ν) = (x0, μ0) then (1 : ℝ) else 0)) =
          (if x = x0 then (1 : ℝ) else 0) := by
      intro x
      by_cases hx : x = x0
      · subst hx
        simp
      · have hne : ∀ ν : Fin 4, (x, ν) ≠ (x0, μ0) := by
          intro ν hν
          exact hx (congrArg Prod.fst hν)
        simp [hne, hx]
    simp_rw [hinner2]
    simp
  calc
    4 * (∑ x : Point N, ∑ ν : Fin 4,
        (if (x, ν) = j then (1 : ℝ) else 0)) ≤ 4 * 1 :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 4 := by norm_num

/-- The indicator count for position two: `(shift x μ, ν) = j`. -/
lemma sum_indicator_shift_snd_le (N : ℕ) (j : LinkIdx N) :
    (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if (shift x μ, ν) = j then (1 : ℝ) else 0)) ≤ 4 := by
  classical
  rcases j with ⟨x0, μ0⟩
  have hinner : ∀ (x : Point N) (μ : Fin 4),
      (∑ ν : Fin 4, (if (shift x μ, ν) = (x0, μ0) then (1 : ℝ) else 0)) =
        (if shift x μ = x0 then (1 : ℝ) else 0) := by
    intro x μ
    by_cases h : shift x μ = x0
    · simp [h]
    · simp [h]
  simp_rw [hinner]
  calc
    (∑ x : Point N, ∑ μ : Fin 4,
        (if shift x μ = x0 then (1 : ℝ) else 0))
        = ∑ μ : Fin 4, ∑ x : Point N,
            (if shift x μ = x0 then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ ≤ ∑ μ : Fin 4, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun μ _ => ?_)
          exact sum_indicator_le_one_of_injective (fun x : Point N => shift x μ)
            (shift_injective μ) x0
    _ = 4 := by norm_num

/-- The indicator count for position three: `(shift x ν, μ) = j`. -/
lemma sum_indicator_shift_fst_le (N : ℕ) (j : LinkIdx N) :
    (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if (shift x ν, μ) = j then (1 : ℝ) else 0)) ≤ 4 := by
  classical
  have hswap : (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if (shift x ν, μ) = j then (1 : ℝ) else 0)) =
      (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (if (shift x μ, ν) = j then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  rw [hswap]
  exact sum_indicator_shift_snd_le N j

/-- **Sharp one-link change bound.** Changing one link value changes
`plaquetteSum` by at most `boundaryD = 32`. -/
lemma abs_plaquetteSum_update_le_32 (N : ℕ) (ω : Config N) (j : LinkIdx N)
    (g h : Fin 8) :
    |plaquetteSum (Function.update ω j g) -
        plaquetteSum (Function.update ω j h)| ≤ boundaryD := by
  classical
  let ω1 : Config N := Function.update ω j g
  let ω2 : Config N := Function.update ω j h
  let term (η : Config N) (x : Point N) (μ ν : Fin 4) : ℝ :=
    SU2.chi (plaquette η x μ ν)
  have hsub : plaquetteSum ω1 - plaquetteSum ω2 =
      ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (term ω1 x μ ν - term ω2 x μ ν) := by
    simp only [plaquetteSum, term, ← Finset.sum_sub_distrib]
  have htri :
      |∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (term ω1 x μ ν - term ω2 x μ ν)|
        ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
            |term ω1 x μ ν - term ω2 x μ ν| := by
    calc
      |∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (term ω1 x μ ν - term ω2 x μ ν)|
          ≤ ∑ x : Point N,
              |∑ μ : Fin 4, ∑ ν : Fin 4,
                (term ω1 x μ ν - term ω2 x μ ν)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Point N, ∑ μ : Fin 4,
              |∑ ν : Fin 4, (term ω1 x μ ν - term ω2 x μ ν)| := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              |term ω1 x μ ν - term ω2 x μ ν| := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            refine Finset.sum_le_sum (fun μ _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ (x : Point N) (μ ν : Fin 4),
      |term ω1 x μ ν - term ω2 x μ ν| ≤
        2 * ((if (x, μ) = j then (1 : ℝ) else 0) +
             (if (shift x μ, ν) = j then (1 : ℝ) else 0) +
             (if (shift x ν, μ) = j then (1 : ℝ) else 0) +
             (if (x, ν) = j then (1 : ℝ) else 0)) := by
    intro x μ ν
    by_cases hhit : (x, μ) = j ∨ (shift x μ, ν) = j ∨
        (shift x ν, μ) = j ∨ (x, ν) = j
    · have hdiff : |term ω1 x μ ν - term ω2 x μ ν| ≤ 2 := by
        dsimp [term]
        have hA := chi_abs_le_one (plaquette ω1 x μ ν)
        have hB := chi_abs_le_one (plaquette ω2 x μ ν)
        rw [abs_le] at hA hB ⊢
        constructor <;> linarith
      have hnonneg : (0 : ℝ) ≤ (if (x, μ) = j then (1 : ℝ) else 0) +
          (if (shift x μ, ν) = j then (1 : ℝ) else 0) +
          (if (shift x ν, μ) = j then (1 : ℝ) else 0) +
          (if (x, ν) = j then (1 : ℝ) else 0) := by positivity
      have hone : (1 : ℝ) ≤ (if (x, μ) = j then (1 : ℝ) else 0) +
          (if (shift x μ, ν) = j then (1 : ℝ) else 0) +
          (if (shift x ν, μ) = j then (1 : ℝ) else 0) +
          (if (x, ν) = j then (1 : ℝ) else 0) := by
        rcases hhit with h1 | h2 | h3 | h4
        · have h2n : 0 ≤ (if (shift x μ, ν) = j then (1 : ℝ) else 0) := by positivity
          have h3n : 0 ≤ (if (shift x ν, μ) = j then (1 : ℝ) else 0) := by positivity
          have h4n : 0 ≤ (if (x, ν) = j then (1 : ℝ) else 0) := by positivity
          rw [if_pos h1]
          linarith
        · have h1n : 0 ≤ (if (x, μ) = j then (1 : ℝ) else 0) := by positivity
          have h3n : 0 ≤ (if (shift x ν, μ) = j then (1 : ℝ) else 0) := by positivity
          have h4n : 0 ≤ (if (x, ν) = j then (1 : ℝ) else 0) := by positivity
          rw [if_pos h2]
          linarith
        · have h1n : 0 ≤ (if (x, μ) = j then (1 : ℝ) else 0) := by positivity
          have h2n : 0 ≤ (if (shift x μ, ν) = j then (1 : ℝ) else 0) := by positivity
          have h4n : 0 ≤ (if (x, ν) = j then (1 : ℝ) else 0) := by positivity
          rw [if_pos h3]
          linarith
        · have h1n : 0 ≤ (if (x, μ) = j then (1 : ℝ) else 0) := by positivity
          have h2n : 0 ≤ (if (shift x μ, ν) = j then (1 : ℝ) else 0) := by positivity
          have h3n : 0 ≤ (if (shift x ν, μ) = j then (1 : ℝ) else 0) := by positivity
          rw [if_pos h4]
          linarith
      nlinarith
    · push Not at hhit
      rcases hhit with ⟨h1, h2, h3, h4⟩
      have heq := plaquette_update_eq_of_not_eq ω j g h x μ ν h1 h2 h3 h4
      have heq' : plaquette ω1 x μ ν = plaquette ω2 x μ ν := heq
      have hzero : term ω1 x μ ν - term ω2 x μ ν = 0 := by
        dsimp [term]
        rw [heq']
        ring
      rw [hzero]
      simp [h1, h2, h3, h4]
  have hsumle :
      (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
          |term ω1 x μ ν - term ω2 x μ ν|)
        ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
            2 * ((if (x, μ) = j then (1 : ℝ) else 0) +
               (if (shift x μ, ν) = j then (1 : ℝ) else 0) +
               (if (shift x ν, μ) = j then (1 : ℝ) else 0) +
               (if (x, ν) = j then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun μ _ => ?_))
    refine Finset.sum_le_sum (fun ν _ => ?_)
    exact hterm x μ ν
  have hA := sum_indicator_first_le N j
  have hB := sum_indicator_shift_snd_le N j
  have hC := sum_indicator_shift_fst_le N j
  have hD := sum_indicator_fourth_le N j
  have htotal :
      (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
          2 * ((if (x, μ) = j then (1 : ℝ) else 0) +
             (if (shift x μ, ν) = j then (1 : ℝ) else 0) +
             (if (shift x ν, μ) = j then (1 : ℝ) else 0) +
             (if (x, ν) = j then (1 : ℝ) else 0)))
        = 2 * ((∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (x, μ) = j then (1 : ℝ) else 0)) +
            (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (shift x μ, ν) = j then (1 : ℝ) else 0)) +
            (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (shift x ν, μ) = j then (1 : ℝ) else 0)) +
            (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (x, ν) = j then (1 : ℝ) else 0))) := by
    simp only [Finset.sum_add_distrib, sum_const_mul_real]
  calc
    |plaquetteSum ω1 - plaquetteSum ω2|
        ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
            |term ω1 x μ ν - term ω2 x μ ν| := by
          rw [hsub]
          exact htri
    _ ≤ ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
          2 * ((if (x, μ) = j then (1 : ℝ) else 0) +
             (if (shift x μ, ν) = j then (1 : ℝ) else 0) +
             (if (shift x ν, μ) = j then (1 : ℝ) else 0) +
             (if (x, ν) = j then (1 : ℝ) else 0)) := hsumle
    _ = 2 * ((∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (x, μ) = j then (1 : ℝ) else 0)) +
            (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (shift x μ, ν) = j then (1 : ℝ) else 0)) +
            (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (shift x ν, μ) = j then (1 : ℝ) else 0)) +
            (∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if (x, ν) = j then (1 : ℝ) else 0))) := htotal
    _ ≤ 2 * (4 + 4 + 4 + 4) := by
          nlinarith
    _ = boundaryD := by norm_num [boundaryD]

/-! ## Coefficients at small `β` with the sharp constant -/

lemma boundary_weight_ratio_update (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β)
    (j : LinkIdx N) (g h : Fin 8) :
    weight N β (Function.update (trivialConfig N) j g) ≤
      (1 + 2 * (β * boundaryD)) *
        weight N β (Function.update (trivialConfig N) j h) := by
  rcases hβ with ⟨hβ0, hβD⟩
  have hβ32 : β * boundaryD ≤ 1 / 2 := beta_boundaryD_le N β ⟨hβ0, hβD⟩
  have hdiff := abs_plaquetteSum_update_le_32 N (trivialConfig N) j g h
  have hS : plaquetteSum (Function.update (trivialConfig N) j g) ≤
      plaquetteSum (Function.update (trivialConfig N) j h) + boundaryD := by
    have h2 := (abs_le.mp hdiff).2
    linarith
  have hmul : β * plaquetteSum (Function.update (trivialConfig N) j g) ≤
      β * plaquetteSum (Function.update (trivialConfig N) j h) + β * boundaryD := by
    have h := mul_le_mul_of_nonneg_left hS hβ0
    nlinarith
  have hx0 : 0 ≤ β * boundaryD := mul_nonneg hβ0 boundaryD_nonneg
  have hexpD := exp_le_one_add_two_mul hx0 hβ32
  unfold weight
  calc
    Real.exp (β * plaquetteSum (Function.update (trivialConfig N) j g))
        ≤ Real.exp (β * plaquetteSum (Function.update (trivialConfig N) j h) +
            β * boundaryD) :=
          Real.exp_le_exp.mpr hmul
    _ = Real.exp (β * plaquetteSum (Function.update (trivialConfig N) j h)) *
          Real.exp (β * boundaryD) := by rw [Real.exp_add]
    _ ≤ Real.exp (β * plaquetteSum (Function.update (trivialConfig N) j h)) *
          (1 + 2 * (β * boundaryD)) :=
          mul_le_mul_of_nonneg_left hexpD (le_of_lt (Real.exp_pos _))
    _ = (1 + 2 * (β * boundaryD)) *
          Real.exp (β * plaquetteSum (Function.update (trivialConfig N) j h)) := by
          ring

lemma boundary_condKernel_ratio_le (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β)
    (j : LinkIdx N) (g h : Fin 8) :
    condKernel N β j (trivialConfig N) g ≤
      (1 + 2 * (β * boundaryD)) *
        condKernel N β j (trivialConfig N) h := by
  have hw := boundary_weight_ratio_update N β hβ j g h
  have hden : 0 < condPartition N β j (trivialConfig N) :=
    condPartition_pos N β j (trivialConfig N)
  have hinv : 0 ≤ (condPartition N β j (trivialConfig N))⁻¹ :=
    inv_nonneg.mpr (le_of_lt hden)
  unfold condKernel
  calc
    weight N β (Function.update (trivialConfig N) j g) /
        condPartition N β j (trivialConfig N)
        = weight N β (Function.update (trivialConfig N) j g) *
            (condPartition N β j (trivialConfig N))⁻¹ := by
          rw [div_eq_mul_inv]
    _ ≤ ((1 + 2 * (β * boundaryD)) *
          weight N β (Function.update (trivialConfig N) j h)) *
            (condPartition N β j (trivialConfig N))⁻¹ :=
          mul_le_mul_of_nonneg_right hw hinv
    _ = (1 + 2 * (β * boundaryD)) *
          (weight N β (Function.update (trivialConfig N) j h) /
            condPartition N β j (trivialConfig N)) := by
          rw [div_eq_mul_inv]
          ring

lemma boundary_abs_condFlipMean_le (N : ℕ) (β : ℝ) (hβ : SU2SmallBeta N β)
    (j : LinkIdx N) :
    |condFlipMean N β j| ≤ 2 * (β * boundaryD) := by
  rcases hβ with ⟨hβ0, hβD⟩
  let K : ℝ := 1 + 2 * (β * boundaryD)
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have hx : 0 ≤ β * boundaryD := mul_nonneg hβ0 boundaryD_nonneg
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
  have hratio : ∀ g h : Fin 8, w g ≤ K * w h := by
    intro g h
    exact boundary_condKernel_ratio_le N β ⟨hβ0, hβD⟩ j g h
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
  have hKm1 : K - 1 = 2 * (β * boundaryD) := by
    dsimp [K]; ring
  rw [← hKm1]
  exact hbound

/-- **Sharp coefficient bound.** In the same small-`β` region, every link
satisfies `C_{V,j} ≤ ((4β)/4) * (2 * boundaryD) / (1 − 3(4β))`, with
`boundaryD = 32`. -/
theorem su2_boundary_coefficient_bound (N : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta N β) (j : LinkIdx N) :
    su2Influence N β j ≤
      ((4 * β) / 4) * (2 * boundaryD) / (1 - 3 * (4 * β)) := by
  rcases hβ with ⟨hβ0, hβD⟩
  have hβ32 : β * boundaryD ≤ 1 / 2 := beta_boundaryD_le N β ⟨hβ0, hβD⟩
  have hDval : boundaryD = (32 : ℝ) := rfl
  rw [hDval] at hβ32
  have hβsmall : 12 * β < 1 := by nlinarith
  have hden : 0 < 1 - 12 * β := by linarith
  have hcoef := boundary_abs_condFlipMean_le N β ⟨hβ0, hβD⟩ j
  have hC : su2Influence N β j = |condFlipMean N β j| := by
    simp [su2Influence]
  rw [hC]
  calc
    |condFlipMean N β j| ≤ 2 * (β * boundaryD) := hcoef
    _ = β * (2 * boundaryD) := by ring
    _ = (β * (2 * boundaryD) / (1 - 12 * β)) * (1 - 12 * β) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hden)]
    _ ≤ β * (2 * boundaryD) / (1 - 12 * β) := by
          have hx0 : 0 ≤ β * (2 * boundaryD) / (1 - 12 * β) :=
            div_nonneg (mul_nonneg hβ0 (by norm_num [boundaryD])) (le_of_lt hden)
          nlinarith
    _ = ((4 * β) / 4) * (2 * boundaryD) / (1 - 3 * (4 * β)) := by
          have hden4 : (1 - 3 * (4 * β)) ≠ 0 := by linarith
          field_simp [hden.ne', hden4]
          ring

/-! ## The boundary-only 64-class cube datum -/

/-- The cube side condition used for the boundary datum: `N ≥ 3`, i.e. cube
side `n = N + 1 ≥ 4`. The count fails at `N = 2` with shortfall `139/4`. -/
def SU2BoundaryLarge (N : ℕ) : Prop := 3 ≤ N

/-- Eight boundary links: one at direction `0`, with base coordinates
`(i mod 4, i div 4, 0, 0)` for `i : Fin 8`. -/
def boundaryLink (N : ℕ) (hN : SU2BoundaryLarge N) (i : Fin 8) : LinkIdx N :=
  have hN3 : 3 ≤ N := hN
  let col : Fin (N + 1) :=
    ⟨i.val % 4, by
      have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
      omega⟩
  let row : Fin (N + 1) :=
    if i.val < 4 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let x : Point N := fun k =>
    if k = 0 then col
    else if k = 1 then row
    else ⟨0, by omega⟩
  (x, 0)

/-- Encode `(boundary link index, Q8 value) ∈ Fin 8 × Fin 8` as one of 64
classes. -/
def boundaryClass (p : Fin 8 × Fin 8) : Fin 64 :=
  ⟨p.1.val * 8 + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega⟩

lemma boundaryClass_injective : Function.Injective boundaryClass := by
  intro p q h
  have hv : p.1.val * 8 + p.2.val = q.1.val * 8 + q.2.val := by
    simpa [boundaryClass] using congrArg Fin.val h
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have hfirst : p.1 = q.1 := by
    apply Fin.ext
    omega
  have hsecond : p.2 = q.2 := by
    apply Fin.ext
    omega
  exact Prod.ext hfirst hsecond

/-- The boundary-only cube datum: `out` has the 64 boundary link-value pairs,
each in its own class; no interior link is in `out`. -/
def su2BoundaryData (N : ℕ) (β : ℝ) (hN : SU2BoundaryLarge N) :
    CubeData (N + 1) where
  Link := Fin 8 × Fin 8
  decEq := inferInstance
  cube := ∅
  out := Finset.univ
  hout_disjoint := by simp
  classOf := boundaryClass
  C := fun p => su2Influence N β (boundaryLink N hN p.1)
  C_nonneg := fun p => by
    unfold su2Influence
    exact abs_nonneg _

/-- The orbit-count target for cube side `n = N + 1`. -/
lemma boundary_orbit_target_ge_64 {N : ℕ} (hN : SU2BoundaryLarge N) :
    (64 : ℝ) ≤
      10 * (((N + 1 : ℕ) : ℝ) / 2) ^ 3 -
        2 * (((N + 1 : ℕ) : ℝ) / 2) ^ 2 := by
  let m : ℝ := (((N + 1 : ℕ) : ℝ) / 2)
  have hm : (2 : ℝ) ≤ m := by
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [m]
    have : ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) := by norm_num
    linarith
  have hm2 : (4 : ℝ) ≤ m ^ 2 := by nlinarith
  have hlin : (9 : ℝ) ≤ 5 * m - 1 := by linarith
  have h1 : 2 * (4 : ℝ) ≤ 2 * m ^ 2 := by nlinarith
  have h2 : 2 * (4 : ℝ) * 9 ≤ 2 * m ^ 2 * (5 * m - 1) :=
    mul_le_mul h1 hlin (by norm_num) (by nlinarith)
  have heq : 2 * m ^ 2 * (5 * m - 1) = 10 * m ^ 3 - 2 * m ^ 2 := by
    ring
  calc
    (64 : ℝ) ≤ 2 * (4 : ℝ) * 9 := by norm_num
    _ ≤ 2 * m ^ 2 * (5 * m - 1) := h2
    _ = 10 * m ^ 3 - 2 * m ^ 2 := heq
    _ = 10 * (((N + 1 : ℕ) : ℝ) / 2) ^ 3 -
          2 * (((N + 1 : ℕ) : ℝ) / 2) ^ 2 := by rfl

/-- **Orbit count for the boundary datum, proved.** For `N ≥ 3`, every one of
the 64 classes has weighted count `64`, below `10m³ − 2m²`. -/
theorem su2_boundary_orbit_count (N : ℕ) (β : ℝ) (hN : SU2BoundaryLarge N) :
    ∀ c : Fin 64,
      (∑ p ∈ (su2BoundaryData N β hN).out.filter
        (fun p => (su2BoundaryData N β hN).classOf p = c),
          (2 * boundaryD : ℝ)) ≤
        10 * (((N + 1 : ℕ) : ℝ) / 2) ^ 3 -
          2 * (((N + 1 : ℕ) : ℝ) / 2) ^ 2 := by
  intro c
  have hcard :
      ((Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
          boundaryClass p = c)).card : ℝ) ≤ 1 := by
    have hnat : (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
        boundaryClass p = c)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact boundaryClass_injective (ha.trans hb.symm)
    exact_mod_cast hnat
  have hsum :
      (∑ p ∈ (su2BoundaryData N β hN).out.filter
        (fun p => (su2BoundaryData N β hN).classOf p = c),
          (2 * boundaryD : ℝ)) =
        ((Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
          boundaryClass p = c)).card : ℝ) * (2 * boundaryD) := by
    simp only [su2BoundaryData]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  have hbd : 0 ≤ 2 * boundaryD := by norm_num [boundaryD]
  have hle : ((Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      boundaryClass p = c)).card : ℝ) * (2 * boundaryD) ≤
      1 * (2 * boundaryD) :=
    mul_le_mul_of_nonneg_right hcard hbd
  have hval : (1 : ℝ) * (2 * boundaryD) = 64 := by norm_num [boundaryD]
  exact (hle.trans_eq hval).trans (boundary_orbit_target_ge_64 hN)

/-- The count target at `N = 2` is `117/4`, below `64`. -/
theorem su2_boundary_orbit_target_at_two :
    10 * (((2 + 1 : ℕ) : ℝ) / 2) ^ 3 -
      2 * (((2 + 1 : ℕ) : ℝ) / 2) ^ 2 = 117 / 4 := by norm_num

/-- The exact shortfall at `N = 2`: `64 - 117/4 = 139/4`. -/
theorem su2_boundary_orbit_shortfall_at_two :
    (64 : ℝ) - (10 * (((2 + 1 : ℕ) : ℝ) / 2) ^ 3 -
      2 * (((2 + 1 : ℕ) : ℝ) / 2) ^ 2) = 139 / 4 := by norm_num

/-- At `N = 2`, the orbit target is strictly below the class weight `64`. -/
theorem su2_boundary_orbit_fails_at_two :
    (10 * (((2 + 1 : ℕ) : ℝ) / 2) ^ 3 -
      2 * (((2 + 1 : ℕ) : ℝ) / 2) ^ 2) < (64 : ℝ) := by norm_num

/-- **Strong-coupling `DSh` for the boundary datum, with no orbit-count
hypothesis.** In the small-`β` region and for `SU2BoundaryLarge N` (`N ≥ 3`),
the boundary-only datum satisfies `DSh` at `alphaStarSU2 (4β) (N+1)`. -/
theorem su2_boundary_strong_coupling (N : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta N β) (hN : SU2BoundaryLarge N) :
    DSh (su2BoundaryData N β hN) (alphaStarSU2 (4 * β) (N + 1)) := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβD : β * strongD N ≤ 1 / 2 := hβ.2
  have hD32 := strongD_ge_32 N
  have hβsmall : 12 * β < 1 := by
    have hβ32 : β * boundaryD ≤ 1 / 2 := beta_boundaryD_le N β ⟨hβ0, hβD⟩
    have hDval : boundaryD = (32 : ℝ) := rfl
    rw [hDval] at hβ32
    nlinarith
  have hβW0 : 0 ≤ 4 * β := by positivity
  have hβ3 : 3 * (4 * β) < 1 := by linarith
  have hn : 0 < N + 1 := Nat.succ_pos N
  exact strong_coupling_DSh hβW0 hβ3 hn (su2BoundaryData N β hN)
    (fun _ => 2 * boundaryD)
    (fun p _ => su2_boundary_coefficient_bound N β ⟨hβ0, hβD⟩
      (boundaryLink N hN p.1))
    (su2_boundary_orbit_count N β hN)

end

end YangMillsGapNext
