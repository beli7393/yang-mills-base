import GapNext.OneCube

/-!
# A finite restricted model with a joint transverse-link coupling

This file gives one concrete model in which `UniformAverageStep` holds with
rational constants. It is **not** SU(2) Yang--Mills: the cube side is fixed
at `n = 2`, the two boundary links carry a coupled two-state Gibbs weight, and
the lattice data are the same at every scale.

The joint law is on two binary transverse links `(x, y)`. The Gibbs weight is
`a = 2` for equal states and `b = 1` for different states. The conditional
difference of one link given the other is `(a - b)/(a + b) = 1/3`; the two
boundary coefficients sum to `2/3`. Since `Ntrans 2 = 1`, the class average
is controlled by `α = 2/3`, and the scale is controlled by `ℓ = 2` for
`a k = 1/(k+1)`.
-/

namespace YangMillsGapNext

/-- Gibbs weight of a pair of transverse links: `2` if equal, `1` if not. -/
def pairWeight (x y : Bool) : ℚ :=
  if x = y then 2 else 1

/-- Partition function of the two-link joint law: `6`. -/
def pairZ : ℚ :=
  pairWeight false false + pairWeight false true +
    pairWeight true false + pairWeight true true

/-- Joint probability of one pair state. -/
def pairProb (x y : Bool) : ℚ :=
  pairWeight x y / pairZ

/-- Conditional influence in the pair model with equal weight `a` and unequal
weight `b`: `(a - b)/(a + b)`. For `(a, b) = (2, 1)` this is `1/3`. -/
def pairInfluence (a b : ℚ) : ℚ :=
  (a - b) / (a + b)

lemma pairZ_eq : pairZ = 6 := by
  norm_num [pairZ, pairWeight]

lemma pairProb_mismatch : pairProb false true = 1 / 6 := by
  norm_num [pairProb, pairWeight, pairZ_eq]

lemma pairProb_equal : pairProb true true = 1 / 3 := by
  norm_num [pairProb, pairWeight, pairZ_eq]

lemma pairInfluence_two_one : pairInfluence 2 1 = 1 / 3 := by
  norm_num [pairInfluence]

/-- One cube datum on `Fin 2` with two boundary links `0` and `1` in class
`0`. Both coefficients are the conditional influence of the coupled pair. -/
def restrictedCube : CubeData 2 where
  Link := Fin 2
  decEq := inferInstance
  cube := ∅
  out := {0, 1}
  hout_disjoint := by simp
  classOf := fun _ => 0
  C := fun _ => (pairInfluence 2 1 : ℝ)
  C_nonneg := by
    intro j
    norm_num [pairInfluence]

/-- The restricted tuning: fixed cube side `n = 2`, spacing `a k = 1/(k+1)`,
and coupling `β k = k`. The same finite joint-law data is used at every `k`. -/
noncomputable def restrictedTuning : TuningFamily where
  a k := 1 / ((k : ℝ) + 1)
  β k := (k : ℝ)
  n _ := 2
  hn k := by norm_num
  heven k := ⟨1, by norm_num⟩
  ha_pos k := by positivity
  ha_zero := by
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, ?_⟩
    intro k hk
    have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : 1 / ε < (k : ℝ) + 1 := by linarith
    have h1 : 1 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hlt
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    simpa [mul_comm] using h1
  hβ_unbounded := by
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt B
    refine ⟨K, ?_⟩
    intro k hk
    have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  data _ := restrictedCube

/-- The restricted tuning is a Wilson tuning by `βW k = 4k`. -/
theorem restrictedTuning_isWilson : IsWilsonTuning restrictedTuning := by
  refine ⟨fun k => 4 * (k : ℝ), ?_, ?_⟩
  · intro k
    simp [restrictedTuning]
  · intro k
    positivity

/-- The class sum of the two boundary coefficients is at most `2/3`. -/
lemma restricted_class_sum_le (c : Fin 64) :
    (∑ j ∈ restrictedCube.out.filter
        (fun j => restrictedCube.classOf j = c), restrictedCube.C j) ≤
      (2 / 3 : ℝ) * Ntrans 2 := by
  by_cases hc : (0 : Fin 64) = c
  · rw [← hc]
    have hf : restrictedCube.out.filter
        (fun j => restrictedCube.classOf j = (0 : Fin 64)) = restrictedCube.out := by
      ext j
      fin_cases j <;> simp [restrictedCube]
    rw [hf]
    change (∑ j ∈ ({0, 1} : Finset (Fin 2)), restrictedCube.C j) ≤
      (2 / 3 : ℝ) * Ntrans 2
    have hsum : (∑ j ∈ ({0, 1} : Finset (Fin 2)), restrictedCube.C j) =
        restrictedCube.C 0 + restrictedCube.C 1 := by
      simp
    rw [hsum]
    norm_num [restrictedCube, pairInfluence, Ntrans]
  · have hf : restrictedCube.out.filter
        (fun j => restrictedCube.classOf j = c) = ∅ := by
      ext j
      fin_cases j <;> simp [restrictedCube, hc]
    rw [hf]
    have hzero : (∑ j ∈ (∅ : Finset (Fin 2)), restrictedCube.C j) = 0 := by simp
    rw [hzero]
    norm_num [Ntrans]

/-- **The restricted model gives `UniformAverageStep` with explicit constants
`α = 2/3` and `ℓ = 2`.** The plan is the canonical plan; the two boundary
links are coupled through the joint law with weights `(2, 1)`. -/
theorem restricted_uniformAverageStep :
    ∃ P : JointResamplingPlan restrictedTuning,
      UniformAverageStep restrictedTuning P := by
  refine ⟨canonicalJointResamplingPlan restrictedTuning, 2 / 3, 2,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    change (2 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 2
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    rw [mul_one_div, div_le_iff₀ hk]
    nlinarith
  · intro k c
    change (∑ j ∈ restrictedCube.out.filter
        (fun j => restrictedCube.classOf j = c), restrictedCube.C j) ≤
      (2 / 3 : ℝ) * Ntrans 2
    exact restricted_class_sum_le c

/-- **The restricted model satisfies `OneCubeEstimate`.** This is the
conditional theorem applied to the concrete `hU` above. -/
theorem restricted_OneCubeEstimate : OneCubeEstimate restrictedTuning :=
  oneCubeEstimate_of_wilson_tuning restrictedTuning
    restrictedTuning_isWilson restricted_uniformAverageStep

end YangMillsGapNext
