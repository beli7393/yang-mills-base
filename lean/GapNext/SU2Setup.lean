import GapNext.OneCube

/-!
# Finite-volume SU(2) Wilson Gibbs specification

This file sets up a finite-volume SU(2) Wilson model on the four-dimensional
torus and states the class-average bound for it. The link variables take values
in a finite subgroup of SU(2): the eight quaternion units `Q8`. The Wilson
weight uses the quaternion real part `chi U = a`, which is one half of the
fundamental trace `Re tr U` of the SU(2) matrix. The partition function is a
finite sum over the eight link values at every link, so Lean can compute it.

The missing analytic input is the uniform class-average bound for the actual
SU(2) Wilson measure. This file proves the finite specification, the
conditional-link kernels, the deterministic budget-to-class-sum step, and the
strong-coupling implication that uses the cluster-expansion hypotheses of
Proposition 68.
-/

namespace YangMillsGapNext

open scoped BigOperators

noncomputable section

/-! ## SU(2) as unit quaternions -/

/-- A unit quaternion `a + b i + c j + d k`; this is SU(2) in the fundamental
two-dimensional representation. -/
structure SU2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1

namespace SU2

/-- The identity element of SU(2). -/
def one : SU2 := ⟨1, 0, 0, 0, by norm_num⟩

/-- Quaternion multiplication on SU(2). -/
def mul (x y : SU2) : SU2 :=
  let A : ℝ := x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d
  let B : ℝ := x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c
  let C : ℝ := x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b
  let D : ℝ := x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a
  ⟨A, B, C, D, by
    have hx : x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 = 1 := x.hnorm
    have hy : y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2 = 1 := y.hnorm
    have h : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 =
        (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) *
          (y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2) := by
      dsimp [A, B, C, D]
      ring
    rw [h, hx, hy]
    norm_num⟩

/-- Quaternion conjugation on SU(2), the group inverse. -/
def inv (x : SU2) : SU2 :=
  ⟨x.a, -x.b, -x.c, -x.d, by
    have hx : x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 = 1 := x.hnorm
    have h : x.a ^ 2 + (-x.b) ^ 2 + (-x.c) ^ 2 + (-x.d) ^ 2 =
        x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 := by ring
    rw [h, hx]⟩

/-- The Wilson character `(1/2) Re tr U = a` for the quaternion `a + bi + cj + dk`. -/
def chi (x : SU2) : ℝ := x.a

end SU2

/-- The eight quaternion units in SU(2). This is a finite subgroup of SU(2),
used as the link-variable approximation. -/
def q8ToSU2 (i : Fin 8) : SU2 :=
  match i.val with
  | 0 => SU2.one
  | 1 => ⟨-1, 0, 0, 0, by norm_num⟩
  | 2 => ⟨0, 1, 0, 0, by norm_num⟩
  | 3 => ⟨0, -1, 0, 0, by norm_num⟩
  | 4 => ⟨0, 0, 1, 0, by norm_num⟩
  | 5 => ⟨0, 0, -1, 0, by norm_num⟩
  | 6 => ⟨0, 0, 0, 1, by norm_num⟩
  | _ => ⟨0, 0, 0, -1, by norm_num⟩

/-! ## The finite torus and its Wilson weight -/

/-- A point of the four-dimensional torus with side `N + 1`. -/
abbrev Point (N : ℕ) := Fin 4 → Fin (N + 1)

/-- A positive-direction link of the torus: its base point and direction. -/
abbrev LinkIdx (N : ℕ) := Point N × Fin 4

/-- A link configuration: one element of the finite SU(2) approximation at
each link. -/
abbrev Config (N : ℕ) := LinkIdx N → Fin 8

/-- Shift a torus point by one step in direction `μ`. -/
def shift {N : ℕ} (x : Point N) (μ : Fin 4) : Point N :=
  Function.update x μ (x μ + 1)

/-- The SU(2) value of the link `(x, μ)` in configuration `ω`. -/
def linkVal {N : ℕ} (ω : Config N) (x : Point N) (μ : Fin 4) : SU2 :=
  q8ToSU2 (ω (x, μ))

/-- The Wilson plaquette holonomy
`U_μ(x) U_ν(x+μ) U_μ(x+ν)^{-1} U_ν(x)^{-1}`. -/
def plaquette {N : ℕ} (ω : Config N) (x : Point N) (μ ν : Fin 4) : SU2 :=
  SU2.mul
    (SU2.mul
      (SU2.mul (linkVal ω x μ) (linkVal ω (shift x μ) ν))
      (SU2.inv (linkVal ω (shift x ν) μ)))
    (SU2.inv (linkVal ω x ν))

/-- The summed Wilson plaquette term `∑_p chi U_p`. -/
def plaquetteSum {N : ℕ} (ω : Config N) : ℝ :=
  ∑ x : Point N, ∑ μ : Fin 4, ∑ ν : Fin 4,
    SU2.chi (plaquette ω x μ ν)

/-- The Wilson Gibbs weight at coupling `β`. -/
def weight (N : ℕ) (β : ℝ) (ω : Config N) : ℝ :=
  Real.exp (β * plaquetteSum ω)

/-- The finite-volume partition function: a finite sum over all link
configurations in the finite SU(2) approximation. -/
def partition (N : ℕ) (β : ℝ) : ℝ :=
  ∑ ω : Config N, weight N β ω

/-- The Gibbs probability of a configuration. -/
def gibbs (N : ℕ) (β : ℝ) (ω : Config N) : ℝ :=
  weight N β ω / partition N β

/-- A distinguished configuration: every link is the identity. -/
def trivialConfig (N : ℕ) : Config N := fun _ => 0

lemma weight_pos (N : ℕ) (β : ℝ) (ω : Config N) : 0 < weight N β ω := by
  unfold weight
  exact Real.exp_pos _

lemma partition_pos (N : ℕ) (β : ℝ) : 0 < partition N β := by
  unfold partition
  have hmem : trivialConfig N ∈ (Finset.univ : Finset (Config N)) :=
    Finset.mem_univ _
  have hnonneg : ∀ ω ∈ (Finset.univ : Finset (Config N)),
      0 ≤ weight N β ω := fun ω _ => le_of_lt (weight_pos N β ω)
  exact lt_of_lt_of_le (weight_pos N β (trivialConfig N))
    (Finset.single_le_sum hnonneg hmem)

lemma gibbs_nonneg (N : ℕ) (β : ℝ) (ω : Config N) : 0 ≤ gibbs N β ω := by
  unfold gibbs
  exact div_nonneg (le_of_lt (weight_pos N β ω))
    (le_of_lt (partition_pos N β))

lemma gibbs_sum_one (N : ℕ) (β : ℝ) :
    (∑ ω : Config N, gibbs N β ω) = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partition_pos N β))

/-! ## Conditional kernels for one transverse link -/

/-- Normalizing sum for the conditional law of one link with all other links
held fixed. -/
def condPartition (N : ℕ) (β : ℝ) (j : LinkIdx N) (ω : Config N) : ℝ :=
  ∑ g : Fin 8, weight N β (Function.update ω j g)

/-- The conditional kernel of link `j`: the probability of value `g` given all
other links. -/
def condKernel (N : ℕ) (β : ℝ) (j : LinkIdx N) (ω : Config N)
    (g : Fin 8) : ℝ :=
  weight N β (Function.update ω j g) / condPartition N β j ω

lemma condPartition_pos (N : ℕ) (β : ℝ) (j : LinkIdx N) (ω : Config N) :
    0 < condPartition N β j ω := by
  unfold condPartition
  have hmem : (0 : Fin 8) ∈ (Finset.univ : Finset (Fin 8)) :=
    Finset.mem_univ _
  have hnonneg : ∀ g ∈ (Finset.univ : Finset (Fin 8)),
      0 ≤ weight N β (Function.update ω j g) :=
    fun g _ => le_of_lt (weight_pos N β (Function.update ω j g))
  exact lt_of_lt_of_le (weight_pos N β (Function.update ω j 0))
    (Finset.single_le_sum hnonneg hmem)

lemma condKernel_nonneg (N : ℕ) (β : ℝ) (j : LinkIdx N) (ω : Config N)
    (g : Fin 8) : 0 ≤ condKernel N β j ω g := by
  unfold condKernel
  exact div_nonneg (le_of_lt (weight_pos N β (Function.update ω j g)))
    (le_of_lt (condPartition_pos N β j ω))

lemma condKernel_sum_one (N : ℕ) (β : ℝ) (j : LinkIdx N) (ω : Config N) :
    (∑ g : Fin 8, condKernel N β j ω g) = 1 := by
  unfold condKernel
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (condPartition_pos N β j ω))

/-! ## Influence and the class-average bound -/

/-- A balanced flip observable on the finite SU(2) approximation: `+1` on
four link values and `-1` on the other four, so its uniform mean is zero. -/
def flipObs (g : Fin 8) : ℝ :=
  if g.val < 4 then 1 else -1

/-- The conditional mean of the flip observable for link `j`. -/
def condFlipMean (N : ℕ) (β : ℝ) (j : LinkIdx N) : ℝ :=
  ∑ g : Fin 8, condKernel N β j (trivialConfig N) g * flipObs g

/-- The boundary coefficient `C_{V,j}` used for the finite SU(2) model: the
absolute conditional flip mean of link `j`. It is a real number computed from
the finite Gibbs weights. -/
def su2Influence (N : ℕ) (β : ℝ) (j : LinkIdx N) : ℝ :=
  |condFlipMean N β j|

/-- A concrete budget equal to the conditional influence. -/
def su2Budget (N : ℕ) (β : ℝ) (j : LinkIdx N) : ℝ :=
  su2Influence N β j

/-- The finite SU(2) cube datum on the torus of side `N + 1`. The cube is
empty in this setup; all links are boundary links and lie in one class. The
coefficients are computed from the conditional kernels of the Gibbs measure. -/
def su2CubeData (N : ℕ) (β : ℝ) : CubeData (N + 1) where
  Link := LinkIdx N
  decEq := inferInstance
  cube := ∅
  out := Finset.univ
  hout_disjoint := by simp
  classOf := fun _ => 0
  C := fun j => su2Influence N β j
  C_nonneg := fun j => by unfold su2Influence; exact abs_nonneg _

/-- The class-average bound for the finite SU(2) Wilson model at one scale:
every residue class has influence at most `α Ntrans (N+1)`. -/
def SU2DSh (N : ℕ) (β : ℝ) (α : ℝ) : Prop :=
  DSh (su2CubeData N β) α

/-- **Deterministic budget-to-class-sum step for the finite SU(2) measure.**
If a budget dominates the conditional coefficient at every link, then it
dominates every class sum. -/
theorem su2_classInfluence_le_budget_sum (N : ℕ) (β : ℝ)
    (B : LinkIdx N → ℝ)
    (hB : ∀ j ∈ (su2CubeData N β).out,
      (su2CubeData N β).C j ≤ B j) (c : Fin 64) :
    (su2CubeData N β).classInfluence c ≤
      ∑ j ∈ (su2CubeData N β).out.filter
        (fun j => (su2CubeData N β).classOf j = c), B j :=
  classInfluence_le_budget_sum (su2CubeData N β) B hB c

/-- If the class budget sums are at most `α Ntrans (N+1)`, then the finite
SU(2) model satisfies `D(n, α)` at scale `N`. -/
theorem su2_DSh_of_class_budget (N : ℕ) (β : ℝ) (α : ℝ)
    (hB : ∀ j ∈ (su2CubeData N β).out,
      (su2CubeData N β).C j ≤ su2Budget N β j)
    (hclass : ∀ c : Fin 64,
      (∑ j ∈ (su2CubeData N β).out.filter
        (fun j => (su2CubeData N β).classOf j = c), su2Budget N β j) ≤
        α * Ntrans (N + 1)) :
    SU2DSh N β α := by
  intro c
  exact (su2_classInfluence_le_budget_sum N β (su2Budget N β) hB c).trans
    (hclass c)

/-- **Uniform statement along a tuning.** There are fixed `α < 1` and
`ℓ > 0` such that the finite SU(2) Wilson model at every scale `k` satisfies
`K_c ≤ α Ntrans (N_k + 1)` and the scale bound `(N_k + 1) a_k ≤ ℓ`. -/
def SU2UniformBound (a : ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∃ α ℓ : ℝ, 0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    (∀ k : ℕ, (N k + 1 : ℝ) * a k ≤ ℓ) ∧
    ∀ k : ℕ, SU2DSh (N k) (β k) α

/-- The deterministic part of the uniform statement: from a per-scale class
budget with one fixed `α < 1` and one fixed `ℓ > 0`, the finite SU(2) model
satisfies `SU2UniformBound`. -/
theorem su2_uniformBound_of_budgets (a : ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ)
    (α ℓ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hℓ : 0 < ℓ)
    (hscale : ∀ k : ℕ, (N k + 1 : ℝ) * a k ≤ ℓ)
    (hB : ∀ k, ∀ j ∈ (su2CubeData (N k) (β k)).out,
      (su2CubeData (N k) (β k)).C j ≤ su2Budget (N k) (β k) j)
    (hclass : ∀ (k : ℕ) (c : Fin 64),
      (∑ j ∈ (su2CubeData (N k) (β k)).out.filter
        (fun j => (su2CubeData (N k) (β k)).classOf j = c),
          su2Budget (N k) (β k) j) ≤ α * Ntrans (N k + 1)) :
    SU2UniformBound a β N :=
  ⟨α, ℓ, hα0, hα1, hℓ, hscale,
    fun k => su2_DSh_of_class_budget (N k) (β k) α (hB k) (hclass k)⟩

/-- **Strong-coupling implication with the Proposition 68 hypotheses.** For
any cube datum, including the finite SU(2) cube datum above, the single-link
coefficient bound and the orbit count give `D(n, alphaStarSU2 βW n)`. This is
the part of the strong-coupling cluster expansion that is algebraic; the two
analytic hypotheses remain to be proved for the actual SU(2) Gibbs measure. -/
theorem su2_strong_coupling_DSh {βW : ℝ} (hβ0 : 0 ≤ βW) (hβ3 : 3 * βW < 1)
    {n : ℕ} (hn : 0 < n) (D : CubeData n) (b : D.Link → ℝ)
    (hC : ∀ j ∈ D.out, D.C j ≤ (βW / 4) * b j / (1 - 3 * βW))
    (hcount : ∀ c : Fin 64,
      (∑ j ∈ D.out.filter (fun j => D.classOf j = c), b j) ≤
        10 * ((n : ℝ) / 2) ^ 3 - 2 * ((n : ℝ) / 2) ^ 2) :
    DSh D (alphaStarSU2 βW n) :=
  strong_coupling_DSh hβ0 hβ3 hn D b hC hcount

end

end YangMillsGapNext
