import Mathlib

/-!
# The one-cube estimate (D)

Source: Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood
and Tristan Romanov, *One Cube Estimate Implies the Yang--Mills Mass Gap*,
hexagon:2610.00341v3, Section X, Definition 42, Theorem 43, Theorem 45, and
Section X.G item (D), p. 34.

The earlier `OneCubeEstimate` in `GapNext.OneBox` was a placeholder
`X 0 b ≤ ψ b`. The papers use the averaged Dobrushin--Shlosman inequality
`D(n, α)` below as the one-cube estimate. We state that version.

The file is deliberately abstract about the lattice Gibbs specification: it
records the data of Definition 42 (the cube `V`, the outside links `A \ V`,
the influence coefficients `C_{V,j}`, the 64 residue classes, and
`N_n = (n/2)^4`). It does not construct the SU(2) Wilson measure.
-/

namespace YangMillsGapNext

open Real
open scoped BigOperators

/-- `N_n = (n/2)^4`, the number of translates of the cube `V` that contain a
given active link (`hexagon:2610.00341v3`, Section X.A, after Definition 42). -/
noncomputable def Ntrans (n : ℕ) : ℝ := ((n : ℝ) / 2) ^ 4

/-- Data of Definition 42 of `hexagon:2610.00341v3` for a cube of even side
`n ≥ 2`. `cube` is `V`; `out` is `A \ V`; `C j` is the boundary influence
`C_{V,j}`; `classOf j` is the class of `j` modulo `2Z^4` (at most 64). -/
structure CubeData (n : ℕ) where
  Link : Type
  [decEq : DecidableEq Link]
  cube : Finset Link
  out : Finset Link
  hout_disjoint : Disjoint cube out
  classOf : Link → Fin 64
  C : Link → ℝ
  C_nonneg : ∀ j, 0 ≤ C j

attribute [instance] CubeData.decEq

/-- `K_c = ∑_{j ∈ c \ V} C_{V,j}`: the total outside influence on class `c`. -/
noncomputable def CubeData.classInfluence {n : ℕ} (D : CubeData n) (c : Fin 64) : ℝ :=
  letI := D.decEq
  ∑ j ∈ D.out.filter (fun j => D.classOf j = c), D.C j

/-- **The one-cube condition `D(n, α)`** (Definition 42 of
`hexagon:2610.00341v3`): `K_c ≤ α N_n` for every class `c`, with
`N_n = (n/2)^4`. -/
def DSh {n : ℕ} (D : CubeData n) (α : ℝ) : Prop :=
  ∀ c : Fin 64, D.classInfluence c ≤ α * Ntrans n

/-- A continuum tuning: lattice spacing `a k`, coupling `β k`, cube side
`n k` (even, at least 2), with `a k → 0` and `β k → ∞`. `data k` supplies
Definition 42's data at scale `k`. -/
structure TuningFamily where
  a : ℕ → ℝ
  β : ℕ → ℝ
  n : ℕ → ℕ
  hn : ∀ k, 2 ≤ n k
  heven : ∀ k, Even (n k)
  ha_pos : ∀ k, 0 < a k
  ha_zero : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → a k < ε
  hβ_unbounded : ∀ B : ℝ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B ≤ β k
  data : ∀ k : ℕ, CubeData (n k)

/-- **`OneCubeEstimate`** is the cube estimate `(D)` of
`hexagon:2610.00341v3`, Section X.G, p. 34: there are `α < 1` and `ℓ > 0`
such that `D(n_k, α)` holds at `β_k` and `n_k a_k ≤ ℓ` for every `k`. -/
def OneCubeEstimate (F : TuningFamily) : Prop :=
  ∃ α ℓ : ℝ, 0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    ∀ k : ℕ, DSh (F.data k) α ∧ (F.n k : ℝ) * F.a k ≤ ℓ

/-- The physical mass lower bound of Theorem 45 when `D(n, α)` holds with
`n a ≤ ℓ`: `m_* = log(1/α)/(2ℓ)`. -/
noncomputable def physicalGap (α ℓ : ℝ) : ℝ :=
  Real.log (1 / α) / (2 * ℓ)

/-- The exponent `α̂_n` of Proposition 68:
`α̂_n = c0/(1 - 12 c0) * (20/n - 8/n²)`. -/
noncomputable def alphaStar (c0 : ℝ) (n : ℕ) : ℝ :=
  c0 / (1 - 12 * c0) * (20 / (n : ℝ) - 8 / (n : ℝ) ^ 2)

/-- The SU(2) specialization of Proposition 68 with `c0 = β_W/4`. -/
noncomputable def alphaStarSU2 (βW : ℝ) (n : ℕ) : ℝ :=
  βW / (1 - 3 * βW) * (5 / (n : ℝ) - 2 / (n : ℝ) ^ 2)

/-- Predicate for a Wilson tuning of SU(2): `β k = β_W k / 4` with
`β_W k ≥ 0`. The full Wilson Gibbs specification is not constructed here. -/
def IsWilsonTuning (F : TuningFamily) : Prop :=
  ∃ βW : ℕ → ℝ, (∀ k, F.β k = βW k / 4) ∧ (∀ k, 0 ≤ βW k)

/-! ## Sub-lemmas -/

/-- Sub-lemma 1: `N_n > 0` for every nonempty cube side. -/
lemma Ntrans_pos {n : ℕ} (hn : 0 < n) : 0 < Ntrans n := by
  unfold Ntrans
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hhalf : 0 < (n : ℝ) / 2 := by positivity
  exact pow_pos hhalf 4

/-- Sub-lemma 2: every class influence `K_c` is nonnegative. -/
lemma classInfluence_nonneg {n : ℕ} (D : CubeData n) (c : Fin 64) :
    0 ≤ D.classInfluence c := by
  unfold CubeData.classInfluence
  exact Finset.sum_nonneg (fun j _ => D.C_nonneg j)

/-- Sub-lemma 3: `D(n, α)` bounds every individual boundary coefficient by
`α N_n`. -/
lemma coeff_le_of_DSh {n : ℕ} (D : CubeData n) {α : ℝ} (hD : DSh D α)
    {j : D.Link} (hj : j ∈ D.out) :
    D.C j ≤ α * Ntrans n := by
  have hmem : j ∈ D.out.filter (fun i => D.classOf i = D.classOf j) := by
    simp [hj]
  have hsingle : D.C j ≤ D.classInfluence (D.classOf j) := by
    unfold CubeData.classInfluence
    exact Finset.single_le_sum (fun i _ => D.C_nonneg i) hmem
  exact hsingle.trans (hD (D.classOf j))

/-- Sub-lemma 4: the Proposition 68 exponent is positive when `0 < c0` and
`12 c0 < 1`. -/
lemma alphaStar_pos {c0 : ℝ} {n : ℕ} (hc0 : 0 < c0)
    (h12 : 12 * c0 < 1) (hn : 0 < n) :
    0 < alphaStar c0 n := by
  unfold alphaStar
  have hden : 0 < 1 - 12 * c0 := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbracket : 0 < 20 / (n : ℝ) - 8 / (n : ℝ) ^ 2 := by
    have hnum : 0 < 20 * (n : ℝ) - 8 := by nlinarith [hn1]
    have heq : 20 / (n : ℝ) - 8 / (n : ℝ) ^ 2 =
        (20 * (n : ℝ) - 8) / (n : ℝ) ^ 2 := by
      field_simp
    rw [heq]
    exact div_pos hnum (pow_pos hnpos 2)
  exact mul_pos (div_pos hc0 hden) hbracket

/-- Sub-lemma 5: in the SU(2) specialization, `α̂_n < 1` once the cube side
exceeds `5 β_W/(1 - 3 β_W)`. -/
lemma alphaStarSU2_lt_one {βW : ℝ} {n : ℕ}
    (hβ0 : 0 ≤ βW) (hβ3 : 3 * βW < 1) (hn : 0 < n)
    (hlarge : 5 * βW / (1 - 3 * βW) < (n : ℝ)) :
    alphaStarSU2 βW n < 1 := by
  unfold alphaStarSU2
  have hden : 0 < 1 - 3 * βW := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlt : 5 * βW < (n : ℝ) * (1 - 3 * βW) := by
    rwa [div_lt_iff₀ hden] at hlarge
  have h2 : 5 * βW * (n : ℝ) < ((n : ℝ) * (1 - 3 * βW)) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hlt hnpos
  have heq : βW / (1 - 3 * βW) * (5 / (n : ℝ) - 2 / (n : ℝ) ^ 2) =
      (βW * (5 * (n : ℝ) - 2)) / ((1 - 3 * βW) * (n : ℝ) ^ 2) := by
    field_simp
  rw [heq, div_lt_one (mul_pos hden (pow_pos hnpos 2))]
  nlinarith [h2]

/-- Sub-lemma 6: the arithmetic of Proposition 68. If the class sums are
bounded by `c0 (10 m³ - 2 m²)/(1 - 12 c0)` with `m = n/2`, then
`D(n, α̂_n)` holds with `α̂_n = c0/(1 - 12 c0) (20/n - 8/n²)`. -/
lemma class_bound_of_coefficient_bound {n : ℕ} (hn : 0 < n) (D : CubeData n)
    (c0 : ℝ) (hc0 : 0 ≤ c0) (h12 : 12 * c0 < 1)
    (hK : ∀ c : Fin 64, D.classInfluence c ≤
      c0 * (10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2) / (1 - 12 * c0)) :
    DSh D (alphaStar c0 n) := by
  intro c
  refine (hK c).trans ?_
  unfold alphaStar Ntrans
  have hden : 1 - 12 * c0 ≠ 0 := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  field_simp
  ring_nf
  exact le_rfl

/-- Sub-lemma 7: the physical gap `m_* = log(1/α)/(2ℓ)` is positive. -/
lemma physicalGap_pos {α ℓ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hℓ : 0 < ℓ) : 0 < physicalGap α ℓ := by
  unfold physicalGap
  have h1 : (1 : ℝ) < 1 / α := by
    rw [lt_div_iff₀ hα0]
    nlinarith
  have hlog : 0 < Real.log (1 / α) := Real.log_pos h1
  exact div_pos hlog (by positivity)

/-- Sub-lemma 8: when `n a ≤ ℓ`, the lattice gap divided by the spacing is at
least the physical gap `m_*`. -/
lemma physicalGap_le_latticeGap_div {α ℓ a : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hℓ : 0 < ℓ) (ha : 0 < a) (hn : 0 < n)
    (hna : (n : ℝ) * a ≤ ℓ) :
    physicalGap α ℓ ≤ (Real.log (1 / α) / (2 * (n : ℝ))) / a := by
  unfold physicalGap
  have h1 : (1 : ℝ) < 1 / α := by
    rw [lt_div_iff₀ hα0]
    nlinarith
  have hlog : 0 < Real.log (1 / α) := Real.log_pos h1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) * a := mul_pos hnpos ha
  have hna_eq : (Real.log (1 / α) / (2 * (n : ℝ))) / a =
      Real.log (1 / α) / (2 * ((n : ℝ) * a)) := by
    field_simp
  rw [hna_eq]
  have hden1 : 0 < 2 * ℓ := by positivity
  have hden2 : 0 < 2 * ((n : ℝ) * a) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [hlog, hna]

/-- Sub-lemma 9: uniform bounds `D(n_k, α)` and `n_k a_k ≤ ℓ` give
`OneCubeEstimate`. -/
theorem oneCubeEstimate_of_uniform_bounds (F : TuningFamily) (α ℓ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hℓ : 0 < ℓ)
    (hD : ∀ k, DSh (F.data k) α)
    (hscale : ∀ k, (F.n k : ℝ) * F.a k ≤ ℓ) :
    OneCubeEstimate F :=
  ⟨α, ℓ, hα0, hα1, hℓ, fun k => ⟨hD k, hscale k⟩⟩

/-- Sub-lemma 10: from `OneCubeEstimate` every class at every scale obeys the
`D(n, α)` class bound. -/
theorem oneCubeEstimate_class_bound {F : TuningFamily} (hE : OneCubeEstimate F) :
    ∃ α ℓ : ℝ, 0 < α ∧ α < 1 ∧ 0 < ℓ ∧
      ∀ k c, (F.data k).classInfluence c ≤ α * Ntrans (F.n k) := by
  rcases hE with ⟨α, ℓ, hα0, hα1, hℓ, h⟩
  exact ⟨α, ℓ, hα0, hα1, hℓ, fun k c => (h k).1 c⟩

/-- Sub-lemma 11: the conditional strong-coupling statement of Proposition 68.
If the boundary coefficients obey the single-link bound
`C_{V,j} ≤ (β_W/4) b_j/(1 - 3 β_W)` and `∑_{j∈c\V} b_j ≤ 10m³ - 2m²`, then
`D(n, α̂_n)` holds with `α̂_n = alphaStarSU2 β_W n`. -/
theorem strong_coupling_DSh {βW : ℝ} (hβ0 : 0 ≤ βW) (hβ3 : 3 * βW < 1)
    {n : ℕ} (hn : 0 < n) (D : CubeData n) (b : D.Link → ℝ)
    (hC : ∀ j ∈ D.out, D.C j ≤ (βW / 4) * b j / (1 - 3 * βW))
    (hcount : ∀ c : Fin 64,
      (∑ j ∈ D.out.filter (fun j => D.classOf j = c), b j) ≤
        10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2) :
    DSh D (alphaStarSU2 βW n) := by
  have hK : ∀ c : Fin 64, D.classInfluence c ≤
      (βW / 4) * (10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2) /
        (1 - 12 * (βW / 4)) := by
    intro c
    have hsum : D.classInfluence c ≤
        (βW / 4) / (1 - 3 * βW) *
          (∑ j ∈ D.out.filter (fun j => D.classOf j = c), b j) := by
      unfold CubeData.classInfluence
      calc
        (∑ j ∈ D.out.filter (fun j => D.classOf j = c), D.C j)
            ≤ ∑ j ∈ D.out.filter (fun j => D.classOf j = c),
                ((βW / 4) * b j / (1 - 3 * βW)) := by
              refine Finset.sum_le_sum (fun j hj => hC j (Finset.mem_filter.mp hj).1)
        _ = (βW / 4) / (1 - 3 * βW) *
              (∑ j ∈ D.out.filter (fun j => D.classOf j = c), b j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              ring
    have hden : 0 < 1 - 3 * βW := by linarith
    have hcoef : 0 ≤ (βW / 4) / (1 - 3 * βW) :=
      div_nonneg (by positivity) hden.le
    have hstep : (βW / 4) / (1 - 3 * βW) *
          (∑ j ∈ D.out.filter (fun j => D.classOf j = c), b j)
        ≤ (βW / 4) / (1 - 3 * βW) *
          (10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (hcount c) hcoef
    have heq : (βW / 4) / (1 - 3 * βW) *
          (10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2)
        = (βW / 4) * (10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2) /
            (1 - 12 * (βW / 4)) := by
      have hd : 1 - 12 * (βW / 4) = 1 - 3 * βW := by ring
      rw [hd]
      ring
    have hfinal := hsum.trans hstep
    rwa [heq] at hfinal
  have h12 : 12 * (βW / 4) < 1 := by linarith
  have hcb := class_bound_of_coefficient_bound hn D (βW / 4) (by positivity) h12 hK
  have hαeq : alphaStar (βW / 4) n = alphaStarSU2 βW n := by
    unfold alphaStar alphaStarSU2
    have h1 : 1 - βW * 3 ≠ 0 := by linarith
    have h2 : 4 - βW * 12 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rwa [hαeq] at hcb

/-- The explicit scale constant of Proposition 68 for a Wilson tuning:
`A_k = alphaStarSU2 (βW k) (n k)`. It depends on the coupling `βW k` and the
cube side `n k`, so it is not uniform in `k` by itself. -/
noncomputable def scaleConstant (βW : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) : ℝ :=
  alphaStarSU2 (βW k) (n k)

/-- Monotonicity of the cube condition in its constant. -/
lemma DSh_mono {n : ℕ} (D : CubeData n) {α β : ℝ} (hαβ : α ≤ β)
    (hD : DSh D α) : DSh D β := by
  intro c
  refine (hD c).trans ?_
  exact mul_le_mul_of_nonneg_right hαβ (by unfold Ntrans; positivity)

/-- A joint transverse-link resampling plan at every scale. `budget k j` is
the averaged influence allowance for a boundary link `j` outside the cube at
scale `k`. `budget_nonneg` and `resampling_bound` are the plan fields; setting
`budget k j = C_{V,j}` builds them with no joint law (see
`canonicalJointResamplingPlan`). The real content is `UniformAverageStep`. -/
structure JointResamplingPlan (F : TuningFamily) where
  budget : ∀ k : ℕ, (F.data k).Link → ℝ
  budget_nonneg : ∀ k j, 0 ≤ budget k j
  resampling_bound : ∀ k (j : (F.data k).Link), j ∈ (F.data k).out →
    (F.data k).C j ≤ budget k j

/-- The uniform average that the resampling plan must give: one fixed
`α < 1`, one fixed `ℓ > 0`, class-budget sums at most `α * Ntrans (n k)` at
every scale, and `n k * a k ≤ ℓ` for every scale. -/
def UniformAverageStep (F : TuningFamily) (P : JointResamplingPlan F) : Prop :=
  ∃ α ℓ : ℝ, 0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    (∀ k : ℕ, (F.n k : ℝ) * F.a k ≤ ℓ) ∧
    ∀ k : ℕ, ∀ c : Fin 64,
      (∑ j ∈ (F.data k).out.filter
        (fun j => (F.data k).classOf j = c), P.budget k j) ≤
        α * Ntrans (F.n k)

/-- The deterministic part of the resampling route: a per-link budget that
dominates every boundary coefficient dominates every class sum. -/
lemma classInfluence_le_budget_sum {n : ℕ} (D : CubeData n)
    (B : D.Link → ℝ) (hB : ∀ j ∈ D.out, D.C j ≤ B j) (c : Fin 64) :
    D.classInfluence c ≤
      ∑ j ∈ D.out.filter (fun j => D.classOf j = c), B j := by
  unfold CubeData.classInfluence
  exact Finset.sum_le_sum (fun j hj => hB j (Finset.mem_filter.mp hj).1)

/-- **Canonical plan (proved, no joint law).** Set `budget k j = C_{V,j}`.
This shows that the fields of `JointResamplingPlan` can always be built; the
joint resampling dependence is not in the plan fields but in the uniform class
average. -/
def canonicalJointResamplingPlan (F : TuningFamily) : JointResamplingPlan F where
  budget k j := (F.data k).C j
  budget_nonneg k j := (F.data k).C_nonneg j
  resampling_bound k j _ := le_rfl

/-- The plan fields alone are vacuous: every `TuningFamily` has a plan. -/
theorem exists_jointResamplingPlan_fields (F : TuningFamily) :
    ∃ P : JointResamplingPlan F, True :=
  ⟨canonicalJointResamplingPlan F, trivial⟩

/-- **Route B reduction (proved).** A joint resampling plan plus its uniform
average step gives `OneCubeEstimate`. -/
theorem oneCubeEstimate_of_joint_resampling (F : TuningFamily)
    (P : JointResamplingPlan F) (hU : UniformAverageStep F P) :
    OneCubeEstimate F := by
  rcases hU with ⟨α, ℓ, hα0, hα1, hℓ, hscale, hclass⟩
  refine oneCubeEstimate_of_uniform_bounds F α ℓ hα0 hα1 hℓ ?_ hscale
  intro k c
  exact (classInfluence_le_budget_sum (F.data k) (P.budget k)
    (P.resampling_bound k) c).trans (hclass k c)

/-- **Plan existence equivalent to `OneCubeEstimate` (proved).** Since the plan
fields are canonical, requiring a plan with the uniform average step is exactly
requiring `OneCubeEstimate`. -/
theorem oneCubeEstimate_iff_exists_uniformAverageStep (F : TuningFamily) :
    OneCubeEstimate F ↔ ∃ P : JointResamplingPlan F, UniformAverageStep F P := by
  constructor
  · rintro ⟨α, ℓ, hα0, hα1, hℓ, h⟩
    refine ⟨canonicalJointResamplingPlan F, α, ℓ, hα0, hα1, hℓ, ?_, ?_⟩
    · intro k
      exact (h k).2
    · intro k c
      simpa [CubeData.classInfluence] using (h k).1 c
  · rintro ⟨P, hU⟩
    exact oneCubeEstimate_of_joint_resampling F P hU

/-- A cube datum with one outside link of coefficient `0` and one class. -/
def zeroCubeData (n : ℕ) : CubeData n where
  Link := Unit
  decEq := inferInstance
  cube := ∅
  out := {()}
  hout_disjoint := by simp
  classOf := fun _ => 0
  C := fun _ => 0
  C_nonneg := by intro j; norm_num

/-- A tuning with `n_k a_k = 2(k+1) -> ∞`: spacing goes to zero and coupling
goes to infinity, but the physical cube size is unbounded. -/
noncomputable def blowupTuning : TuningFamily where
  a k := 1 / ((k : ℝ) + 1)
  β k := (k : ℝ)
  n k := 2 * (k + 1) ^ 2
  hn k := by
    have hk1 : 1 ≤ k + 1 := by omega
    have h2 : 1 ≤ (k + 1) * (k + 1) := by
      simpa using Nat.mul_le_mul hk1 hk1
    rw [pow_two]
    omega
  heven k := ⟨(k + 1) ^ 2, by ring⟩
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
  data k := zeroCubeData (2 * (k + 1) ^ 2)

/-- `blowupTuning` is a Wilson tuning: take `β_W k = 4k`. -/
theorem blowupTuning_isWilson : IsWilsonTuning blowupTuning := by
  refine ⟨fun k => 4 * (k : ℝ), ?_, ?_⟩
  · intro k
    simp [blowupTuning]
    ring
  · intro k
    positivity

/-- **Refutation witness: no uniform scale `ℓ` exists for `blowupTuning`.** -/
theorem blowupTuning_no_scale_bound :
    ¬ ∃ ℓ : ℝ, 0 < ℓ ∧
      ∀ k : ℕ, (blowupTuning.n k : ℝ) * blowupTuning.a k ≤ ℓ := by
  rintro ⟨ℓ, hℓ, hbound⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (ℓ / 2)
  have hprod : (blowupTuning.n K : ℝ) * blowupTuning.a K =
      2 * ((K : ℝ) + 1) := by
    simp [blowupTuning]
    field_simp
    ring
  have hb : (blowupTuning.n K : ℝ) * blowupTuning.a K ≤ ℓ := hbound K
  rw [hprod] at hb
  linarith

/-- **Refutation: `IsWilsonTuning` alone does not give `OneCubeEstimate`.** -/
theorem blowupTuning_not_OneCubeEstimate : ¬ OneCubeEstimate blowupTuning := by
  rintro ⟨α, ℓ, hα0, hα1, hℓ, h⟩
  exact blowupTuning_no_scale_bound ⟨ℓ, hℓ, fun k => (h k).2⟩

/-- **Refutation of the former general claim from `IsWilsonTuning` alone.** -/
theorem blowupTuning_not_exists_uniformAverageStep :
    ¬ ∃ P : JointResamplingPlan blowupTuning, UniformAverageStep blowupTuning P := by
  intro hE
  exact blowupTuning_not_OneCubeEstimate
    ((oneCubeEstimate_iff_exists_uniformAverageStep blowupTuning).mpr hE)

/-- The former theorem `∀ F, IsWilsonTuning F → ∃ P, UniformAverageStep F P` is
false: `blowupTuning` is a counterexample. -/
theorem not_forall_exists_jointResamplingPlan_of_wilson_tuning :
    ¬ (∀ F : TuningFamily, IsWilsonTuning F →
      ∃ P : JointResamplingPlan F, UniformAverageStep F P) := by
  intro h
  exact blowupTuning_not_exists_uniformAverageStep
    (h blowupTuning blowupTuning_isWilson)

/-- **Conditional Sub-lemma 12 (proved, no sorry).** The Wilson tuning plus an
explicit joint-resampling uniform average step gives `OneCubeEstimate`.
`IsWilsonTuning F` alone is not enough (`blowupTuning`). The missing analytic
input is the hypothesis `hU`; the actual Wilson Gibbs law and its uniform
class-average bound are not constructed here. -/
theorem oneCubeEstimate_of_wilson_tuning (F : TuningFamily)
    (hW : IsWilsonTuning F)
    (hU : ∃ P : JointResamplingPlan F, UniformAverageStep F P) :
    OneCubeEstimate F :=
  (oneCubeEstimate_iff_exists_uniformAverageStep F).mpr hU

end YangMillsGapNext
