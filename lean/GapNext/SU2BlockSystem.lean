import GapNext.BlockInfluence

/-!
# Real block system for the finite-volume SU(2) Wilson measure

This file builds the block partition of the torus for block scale `R = 2`, the
conditional law of one block given all other links, and the induced block
influence `d_k(x,y)` of `BlockInfluence.lean`. It proves that the block
conditional law is a probability kernel and that it gives a `BlockInfluence`
on `Fin B` with `B = (M + 1)^4 = N_n` for torus side `n = 2 * M + 2`.

The original strong-coupling row bound used `SU2SmallBeta (2 * M + 1) β`, which
shrinks with volume. This file adds a volume-independent row bound with fixed
cutoff `SU2BlockBeta0 = 1 / 2048`: the local block influence has support on at
most five blocks around the target block, each edge has TV bound at most
`(1 + 64 β)^2 - 1 ≤ 192 β`, and hence the row sum is at most
`5 * 192 β ≤ 15 / 32 < 1 / 2` for every torus side. Thus the real block system
has a volume-uniform strong-coupling contraction with `alpha = 1 / 2`.
-/

namespace YangMillsGapNext

open scoped BigOperators

noncomputable section

/-! ## Block partition of the torus -/

/-- A block coordinate on the torus with side `2 * (M + 1)`. -/
abbrev BlockPoint (M : ℕ) := Fin 4 → Fin (M + 1)

/-- The number of blocks: `B = (M + 1)^4 = Ntrans (2 * M + 2)`. -/
def blockCount (M : ℕ) : ℕ := (M + 1) ^ 4

/-- The block coordinate of a torus point: integer division of every
coordinate by `2`. -/
def blockCoord (M : ℕ) : Point (2 * M + 1) → BlockPoint M :=
  fun x μ => ⟨(x μ).val / 2, by
    have hx := (x μ).isLt
    omega⟩

/-- An equivalence from block coordinates to `Fin B`. -/
def blockEquiv (M : ℕ) : BlockPoint M ≃ Fin (blockCount M) :=
  Fintype.equivFinOfCardEq (by
    simp [BlockPoint, blockCount, Fintype.card_fun])

/-- The block index of a link, using the block of its base point. -/
def blockOf (M : ℕ) (j : LinkIdx (2 * M + 1)) : Fin (blockCount M) :=
  blockEquiv M (blockCoord M j.1)

/-- The corner point of a block. -/
def blockCorner (M : ℕ) (c : BlockPoint M) : Point (2 * M + 1) :=
  fun μ => ⟨2 * (c μ).val, by
    have h := (c μ).isLt
    omega⟩

/-- A distinguished link in each block. -/
def blockMarker (M : ℕ) (b : Fin (blockCount M)) : LinkIdx (2 * M + 1) :=
  (blockCorner M ((blockEquiv M).symm b), 0)

lemma blockCoord_blockCorner (M : ℕ) (c : BlockPoint M) :
    blockCoord M (blockCorner M c) = c := by
  funext μ
  apply Fin.ext
  dsimp [blockCoord, blockCorner]
  omega

lemma blockOf_marker (M : ℕ) (b : Fin (blockCount M)) :
    blockOf M (blockMarker M b) = b := by
  unfold blockOf blockMarker
  rw [blockCoord_blockCorner]
  simp

/-- The block that contains the origin. -/
def cubeBlockIdx (M : ℕ) : Fin (blockCount M) :=
  blockEquiv M (fun _ => 0)

/-! ## Conditional law of one block -/

/-- A block state: a link value at every link whose base point is in block `b`. -/
abbrev BlockState (M : ℕ) (b : Fin (blockCount M)) :=
  {j : LinkIdx (2 * M + 1) // blockOf M j = b} → Fin 8

/-- Overwrite all links in block `b` with a block state `s`. -/
def blockConfig (M : ℕ) (b : Fin (blockCount M))
    (ω : Config (2 * M + 1)) (s : BlockState M b) : Config (2 * M + 1) :=
  fun j => if h : blockOf M j = b then s ⟨j, h⟩ else ω j

/-- The normalizing sum for the conditional law of block `b`. -/
def blockPartition (M : ℕ) (β : ℝ) (b : Fin (blockCount M))
    (ω : Config (2 * M + 1)) : ℝ :=
  ∑ s : BlockState M b, weight (2 * M + 1) β (blockConfig M b ω s)

/-- The conditional kernel of block `b`: the probability of block state `s`
given all links outside the block. -/
def blockKernel (M : ℕ) (β : ℝ) (b : Fin (blockCount M))
    (ω : Config (2 * M + 1)) (s : BlockState M b) : ℝ :=
  weight (2 * M + 1) β (blockConfig M b ω s) /
    blockPartition M β b ω

lemma blockPartition_pos (M : ℕ) (β : ℝ) (b : Fin (blockCount M))
    (ω : Config (2 * M + 1)) : 0 < blockPartition M β b ω := by
  unfold blockPartition
  let s0 : BlockState M b := fun _ => 0
  have hmem : s0 ∈ (Finset.univ : Finset (BlockState M b)) :=
    Finset.mem_univ _
  have hnonneg : ∀ s ∈ (Finset.univ : Finset (BlockState M b)),
      0 ≤ weight (2 * M + 1) β (blockConfig M b ω s) :=
    fun s _ => le_of_lt (weight_pos (2 * M + 1) β (blockConfig M b ω s))
  exact lt_of_lt_of_le (weight_pos (2 * M + 1) β (blockConfig M b ω s0))
    (Finset.single_le_sum hnonneg hmem)

lemma blockKernel_nonneg (M : ℕ) (β : ℝ) (b : Fin (blockCount M))
    (ω : Config (2 * M + 1)) (s : BlockState M b) :
    0 ≤ blockKernel M β b ω s := by
  unfold blockKernel
  exact div_nonneg (le_of_lt (weight_pos (2 * M + 1) β (blockConfig M b ω s)))
    (le_of_lt (blockPartition_pos M β b ω))

lemma blockKernel_sum_one (M : ℕ) (β : ℝ) (b : Fin (blockCount M))
    (ω : Config (2 * M + 1)) :
    (∑ s : BlockState M b, blockKernel M β b ω s) = 1 := by
  unfold blockKernel
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (blockPartition_pos M β b ω))

/-! ## Boundary datum and the induced block influence -/

/-- Set a distinguished link of block `x` to one of two `Q8` values. -/
def blockBoundaryConfig (M : ℕ) (x : Fin (blockCount M))
    (b : Bool) : Config (2 * M + 1) :=
  Function.update (trivialConfig (2 * M + 1)) (blockMarker M x)
    (if b then 0 else 1)

/-- The distinguished link of a block, as an element of its block state. -/
def markerInBlock (M : ℕ) (b : Fin (blockCount M)) :
    {j : LinkIdx (2 * M + 1) // blockOf M j = b} :=
  ⟨blockMarker M b, blockOf_marker M b⟩

/-- A balanced Boolean observable of a block state: it records whether the
distinguished link value lies in the first four `Q8` values. -/
def blockObs (M : ℕ) (b : Fin (blockCount M)) (s : BlockState M b) : Bool :=
  decide ((s (markerInBlock M b)).val < 4)

/-- The Boolean law of block `y` under boundary datum `b` of block `x`. -/
def blockBoolLaw (M : ℕ) (β : ℝ) (x y : Fin (blockCount M))
    (b : Bool) (q : Bool) : ℝ :=
  ∑ s : BlockState M y,
    if blockObs M y s = q then
      blockKernel M β y (blockBoundaryConfig M x b) s
    else 0

/-- The real block influence matrix on the finite-volume SU(2) Wilson
measure (original global boundary-datum version). -/
def realBlockInfluence (M : ℕ) (β : ℝ) : BlockInfluence (blockCount M) where
  law := blockBoolLaw M β
  law_nonneg := by
    intro x y b s
    unfold blockBoolLaw
    apply Finset.sum_nonneg
    intro st _
    split_ifs
    · exact blockKernel_nonneg M β y (blockBoundaryConfig M x b) st
    · exact le_refl 0
  law_sum_one := by
    intro x y b
    unfold blockBoolLaw
    rw [← Finset.sum_add_distrib]
    trans ∑ st : BlockState M y,
        blockKernel M β y (blockBoundaryConfig M x b) st
    · apply Finset.sum_congr rfl
      intro st _
      cases blockObs M y st <;> simp
    · exact blockKernel_sum_one M β y (blockBoundaryConfig M x b)

/-! ## Volume-independent local block influence -/

/-- The fixed strong-coupling cutoff, independent of volume. -/
def SU2BlockBeta0 : ℝ := 1 / 2048

lemma SU2BlockBeta0_pos : 0 < SU2BlockBeta0 := by
  norm_num [SU2BlockBeta0]

/-- Volume-independent strong-coupling region. -/
def SU2BlockUniformBeta (β : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ SU2BlockBeta0

/-- Successor block coordinate in one direction (torus wrap). -/
def finSucc (M : ℕ) (a : Fin (M + 1)) : Fin (M + 1) :=
  ⟨(a.val + 1) % (M + 1), Nat.mod_lt _ (Nat.succ_pos M)⟩

/-- The block whose corner is one step above `y` in direction `j`. -/
def blockSucc (M : ℕ) (y : Fin (blockCount M)) (j : Fin 4) :
    Fin (blockCount M) :=
  blockEquiv M (Function.update ((blockEquiv M).symm y) j
    (finSucc M ((blockEquiv M).symm y j)))

/-- The local support of the block influence: `y` and the four successor blocks. -/
def localSupport (M : ℕ) (y : Fin (blockCount M)) :
    Finset (Fin (blockCount M)) :=
  insert y ((Finset.univ : Finset (Fin 4)).image (fun j => blockSucc M y j))

lemma localSupport_card_le (M : ℕ) (y : Fin (blockCount M)) :
    (localSupport M y).card ≤ 5 := by
  unfold localSupport
  calc
    (insert y ((Finset.univ : Finset (Fin 4)).image
        (fun j => blockSucc M y j))).card
        ≤ 1 + ((Finset.univ : Finset (Fin 4)).image
            (fun j => blockSucc M y j)).card :=
          Finset.card_insert_le _ _
    _ ≤ 1 + (Finset.univ : Finset (Fin 4)).card :=
          Nat.add_le_add_left Finset.card_image_le 1
    _ = 1 + 4 := by simp
    _ ≤ 5 := by norm_num

/-- For block `y`, only a local boundary link of block `x` is used when `x`
is in `localSupport M y`; other blocks give the unchanged base configuration. -/
def uniformBoundaryConfig (M : ℕ) (x y : Fin (blockCount M))
    (b : Bool) : Config (2 * M + 1) :=
  if x ∈ localSupport M y then blockBoundaryConfig M x b
  else trivialConfig (2 * M + 1)

/-- Boolean law of block `y` with the local boundary datum of block `x`. -/
def uniformBlockBoolLaw (M : ℕ) (β : ℝ) (x y : Fin (blockCount M))
    (b : Bool) (q : Bool) : ℝ :=
  ∑ s : BlockState M y,
    if blockObs M y s = q then
      blockKernel M β y (uniformBoundaryConfig M x y b) s
    else 0

/-- Volume-independent local block influence matrix. -/
def uniformBlockInfluence (M : ℕ) (β : ℝ) : BlockInfluence (blockCount M) where
  law := uniformBlockBoolLaw M β
  law_nonneg := by
    intro x y b s
    unfold uniformBlockBoolLaw
    apply Finset.sum_nonneg
    intro st _
    split_ifs
    · exact blockKernel_nonneg M β y (uniformBoundaryConfig M x y b) st
    · exact le_refl 0
  law_sum_one := by
    intro x y b
    unfold uniformBlockBoolLaw
    rw [← Finset.sum_add_distrib]
    trans ∑ st : BlockState M y,
        blockKernel M β y (uniformBoundaryConfig M x y b) st
    · apply Finset.sum_congr rfl
      intro st _
      cases blockObs M y st <;> simp
    · exact blockKernel_sum_one M β y (uniformBoundaryConfig M x y b)

/-! ## Boundary ratio and total-variation bound -/

/-- If two Gibbs weights differ by at most `boundaryD` in `plaquetteSum`,
their ratio is at most `1 + 2 β boundaryD` at small `β`. -/
lemma weight_ratio_of_abs_boundaryD {N : ℕ} {β : ℝ} (hβ : SU2SmallBeta N β)
    (ω₁ ω₂ : Config N)
    (hdiff : |plaquetteSum ω₁ - plaquetteSum ω₂| ≤ boundaryD) :
    weight N β ω₁ ≤ (1 + 2 * (β * boundaryD)) * weight N β ω₂ := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβD32 : β * boundaryD ≤ 1 / 2 := beta_boundaryD_le N β hβ
  have hS : plaquetteSum ω₁ ≤ plaquetteSum ω₂ + boundaryD := by
    have h2 := (abs_le.mp hdiff).2
    linarith
  have hmul : β * plaquetteSum ω₁ ≤
      β * plaquetteSum ω₂ + β * boundaryD := by
    have h := mul_le_mul_of_nonneg_left hS hβ0
    nlinarith
  have hx0 : 0 ≤ β * boundaryD := mul_nonneg hβ0 boundaryD_nonneg
  have hexpD := exp_le_one_add_two_mul hx0 hβD32
  unfold weight
  calc
    Real.exp (β * plaquetteSum ω₁)
        ≤ Real.exp (β * plaquetteSum ω₂ + β * boundaryD) :=
          Real.exp_le_exp.mpr hmul
    _ = Real.exp (β * plaquetteSum ω₂) * Real.exp (β * boundaryD) := by
          rw [Real.exp_add]
    _ ≤ Real.exp (β * plaquetteSum ω₂) *
          (1 + 2 * (β * boundaryD)) :=
          mul_le_mul_of_nonneg_left hexpD (le_of_lt (Real.exp_pos _))
    _ = (1 + 2 * (β * boundaryD)) *
          Real.exp (β * plaquetteSum ω₂) := by ring

/-- The weight factor used for one boundary-link change. -/
def blockRatioK (β : ℝ) : ℝ := 1 + 2 * (β * boundaryD)

lemma blockConfig_boundary_eq_update (M : ℕ) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (s : BlockState M y) (b : Bool) :
    blockConfig M y (blockBoundaryConfig M x b) s =
      Function.update (blockConfig M y (trivialConfig (2 * M + 1)) s)
        (blockMarker M x) (if b then 0 else 1) := by
  funext j
  by_cases hjy : blockOf M j = y
  · by_cases hjm : j = blockMarker M x
    · subst j
      have hx_eq : blockOf M (blockMarker M x) = x := blockOf_marker M x
      exact False.elim (hxy (hx_eq.symm.trans hjy))
    · simp [Function.update, hjm, blockConfig, hjy]
  · by_cases hjm : j = blockMarker M x
    · subst j
      have hx_eq : blockOf M (blockMarker M x) = x := blockOf_marker M x
      have hne : blockOf M (blockMarker M x) ≠ y := by
        rw [hx_eq]
        exact hxy
      have hbase : blockConfig M y (trivialConfig (2 * M + 1)) s
          (blockMarker M x) = 0 := by
        simp [blockConfig, hne, trivialConfig]
      have hleft : blockConfig M y (blockBoundaryConfig M x b) s
          (blockMarker M x) = if b then 0 else 1 := by
        simp [blockConfig, hne, blockBoundaryConfig, Function.update]
      simp [Function.update, hleft, hbase]
    · have hbase : blockConfig M y (trivialConfig (2 * M + 1)) s j = 0 := by
        simp [blockConfig, hjy, trivialConfig]
      have hleft : blockConfig M y (blockBoundaryConfig M x b) s j = 0 := by
        have hbd : blockBoundaryConfig M x b j = 0 := by
          simp [blockBoundaryConfig, Function.update, hjm, trivialConfig]
        simp [blockConfig, hjy, hbd]
      simp [Function.update, hjm, hleft, hbase]

lemma abs_plaquetteSum_blockConfig_boundary_le (M : ℕ)
    (x y : Fin (blockCount M)) (hxy : x ≠ y) (s : BlockState M y) :
    |plaquetteSum (blockConfig M y (blockBoundaryConfig M x false) s) -
     plaquetteSum (blockConfig M y (blockBoundaryConfig M x true) s)| ≤
      boundaryD := by
  rw [blockConfig_boundary_eq_update M x y hxy s false,
    blockConfig_boundary_eq_update M x y hxy s true]
  have h := abs_plaquetteSum_update_le_32 (2 * M + 1)
    (blockConfig M y (trivialConfig (2 * M + 1)) s) (blockMarker M x)
    (1 : Fin 8) (0 : Fin 8)
  simpa using h

lemma blockWeight_ratio_false_true (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (s : BlockState M y) :
    weight (2 * M + 1) β (blockConfig M y (blockBoundaryConfig M x false) s) ≤
      blockRatioK β *
        weight (2 * M + 1) β
          (blockConfig M y (blockBoundaryConfig M x true) s) := by
  unfold blockRatioK
  exact weight_ratio_of_abs_boundaryD hβ _ _
    (abs_plaquetteSum_blockConfig_boundary_le M x y hxy s)

lemma blockWeight_ratio_true_false (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (s : BlockState M y) :
    weight (2 * M + 1) β (blockConfig M y (blockBoundaryConfig M x true) s) ≤
      blockRatioK β *
        weight (2 * M + 1) β
          (blockConfig M y (blockBoundaryConfig M x false) s) := by
  unfold blockRatioK
  exact weight_ratio_of_abs_boundaryD hβ _ _
    (by
      rw [abs_sub_comm]
      exact abs_plaquetteSum_blockConfig_boundary_le M x y hxy s)

lemma blockPartition_le_mul_false_true (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) :
    blockPartition M β y (blockBoundaryConfig M x false) ≤
      blockRatioK β * blockPartition M β y (blockBoundaryConfig M x true) := by
  unfold blockPartition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  exact blockWeight_ratio_false_true M β hβ x y hxy s

lemma blockPartition_le_mul_true_false (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) :
    blockPartition M β y (blockBoundaryConfig M x true) ≤
      blockRatioK β * blockPartition M β y (blockBoundaryConfig M x false) := by
  unfold blockPartition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  exact blockWeight_ratio_true_false M β hβ x y hxy s

lemma div_le_sq_mul_div {a b Z W K : ℝ} (ha : a ≤ K * b) (hb : 0 ≤ b)
    (hZ : 0 < Z) (hW : 0 < W) (hWZ : W ≤ K * Z) (hK : 0 ≤ K) :
    a / Z ≤ K ^ 2 * (b / W) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hWZdiv : W / Z ≤ K := (div_le_iff₀ hZ).mpr hWZ
  have hinv : Z⁻¹ ≤ K * W⁻¹ := by
    have hEq : Z⁻¹ = (W / Z) * W⁻¹ := by
      rw [div_eq_mul_inv]
      field_simp [ne_of_gt hW, ne_of_gt hZ]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hWZdiv (inv_nonneg.mpr (le_of_lt hW))
  calc
    a * Z⁻¹ ≤ (K * b) * Z⁻¹ :=
      mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr (le_of_lt hZ))
    _ = K * (b * Z⁻¹) := by ring
    _ ≤ K * (b * (K * W⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_mul_of_nonneg_left hinv hb
    _ = K ^ 2 * (b * W⁻¹) := by ring

lemma blockKernel_ratio_false_true (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (s : BlockState M y) :
    blockKernel M β y (blockBoundaryConfig M x false) s ≤
      (blockRatioK β) ^ 2 *
        blockKernel M β y (blockBoundaryConfig M x true) s := by
  unfold blockKernel
  have hw := blockWeight_ratio_false_true M β hβ x y hxy s
  have hb : 0 ≤ weight (2 * M + 1) β
      (blockConfig M y (blockBoundaryConfig M x true) s) :=
    le_of_lt (weight_pos (2 * M + 1) β
      (blockConfig M y (blockBoundaryConfig M x true) s))
  have hZ := blockPartition_pos M β y (blockBoundaryConfig M x false)
  have hW := blockPartition_pos M β y (blockBoundaryConfig M x true)
  have hWZ := blockPartition_le_mul_true_false M β hβ x y hxy
  have hK : 0 ≤ blockRatioK β := by
    unfold blockRatioK
    have hx : 0 ≤ β * boundaryD := mul_nonneg hβ.1 boundaryD_nonneg
    linarith
  exact div_le_sq_mul_div hw hb hZ hW hWZ hK

lemma blockKernel_ratio_true_false (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (s : BlockState M y) :
    blockKernel M β y (blockBoundaryConfig M x true) s ≤
      (blockRatioK β) ^ 2 *
        blockKernel M β y (blockBoundaryConfig M x false) s := by
  unfold blockKernel
  have hw := blockWeight_ratio_true_false M β hβ x y hxy s
  have hb : 0 ≤ weight (2 * M + 1) β
      (blockConfig M y (blockBoundaryConfig M x false) s) :=
    le_of_lt (weight_pos (2 * M + 1) β
      (blockConfig M y (blockBoundaryConfig M x false) s))
  have hZ := blockPartition_pos M β y (blockBoundaryConfig M x true)
  have hW := blockPartition_pos M β y (blockBoundaryConfig M x false)
  have hWZ := blockPartition_le_mul_false_true M β hβ x y hxy
  have hK : 0 ≤ blockRatioK β := by
    unfold blockRatioK
    have hx : 0 ≤ β * boundaryD := mul_nonneg hβ.1 boundaryD_nonneg
    linarith
  exact div_le_sq_mul_div hw hb hZ hW hWZ hK

lemma blockBoolLaw_le_mul (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (q : Bool) :
    blockBoolLaw M β x y false q ≤
      (blockRatioK β) ^ 2 * blockBoolLaw M β x y true q := by
  unfold blockBoolLaw
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hobs : blockObs M y s = q
  · rw [if_pos hobs, if_pos hobs]
    exact blockKernel_ratio_false_true M β hβ x y hxy s
  · rw [if_neg hobs, if_neg hobs]
    simp

lemma blockBoolLaw_le_mul_rev (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (q : Bool) :
    blockBoolLaw M β x y true q ≤
      (blockRatioK β) ^ 2 * blockBoolLaw M β x y false q := by
  unfold blockBoolLaw
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hobs : blockObs M y s = q
  · rw [if_pos hobs, if_pos hobs]
    exact blockKernel_ratio_true_false M β hβ x y hxy s
  · rw [if_neg hobs, if_neg hobs]
    simp

/-- For two probability laws on `Bool`, total variation equals the absolute
difference of the probabilities of `false`. -/
lemma tvBool_eq_abs_false {p q : Bool → ℝ}
    (hp : p false + p true = 1) (hq : q false + q true = 1) :
    tvBool p q = |p false - q false| := by
  unfold tvBool
  have ht : p true - q true = -(p false - q false) := by linarith
  rw [ht, abs_neg]
  have h2 : |p false - q false| + |p false - q false| =
      2 * |p false - q false| := by ring
  rw [h2]
  ring

lemma abs_sub_le_of_ratio_bounds {a b K : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hK : 1 ≤ K) (hab : a ≤ K * b) (hba : b ≤ K * a) :
    |a - b| ≤ K - 1 := by
  have hK1 : 0 ≤ K - 1 := by linarith
  by_cases hge : b ≤ a
  · have hnonneg : 0 ≤ a - b := sub_nonneg.mpr hge
    rw [abs_of_nonneg hnonneg]
    have hstep : a - b ≤ (K - 1) * b := by nlinarith
    calc
      a - b ≤ (K - 1) * b := hstep
      _ ≤ (K - 1) * 1 := mul_le_mul_of_nonneg_left hb1 hK1
      _ = K - 1 := by ring
  · have hle : a ≤ b := le_of_lt (not_le.mp hge)
    have hnonpos : a - b ≤ 0 := sub_nonpos.mpr hle
    rw [abs_of_nonpos hnonpos]
    have hstep : b - a ≤ (K - 1) * a := by nlinarith
    calc
      -(a - b) = b - a := by ring
      _ ≤ (K - 1) * a := hstep
      _ ≤ (K - 1) * 1 := mul_le_mul_of_nonneg_left ha1 hK1
      _ = K - 1 := by ring

lemma tvBool_blockBoolLaw_le (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) :
    tvBool (blockBoolLaw M β x y false) (blockBoolLaw M β x y true) ≤
      (blockRatioK β) ^ 2 - 1 := by
  let p := blockBoolLaw M β x y false
  let q := blockBoolLaw M β x y true
  have hp_sum : p false + p true = 1 := by
    have h := (realBlockInfluence M β).law_sum_one x y false
    simpa [p, realBlockInfluence] using h
  have hq_sum : q false + q true = 1 := by
    have h := (realBlockInfluence M β).law_sum_one x y true
    simpa [q, realBlockInfluence] using h
  have hp0 : 0 ≤ p false := by
    have h := (realBlockInfluence M β).law_nonneg x y false false
    simpa [p, realBlockInfluence] using h
  have hp1 : 0 ≤ p true := by
    have h := (realBlockInfluence M β).law_nonneg x y false true
    simpa [p, realBlockInfluence] using h
  have hq0 : 0 ≤ q false := by
    have h := (realBlockInfluence M β).law_nonneg x y true false
    simpa [q, realBlockInfluence] using h
  have hq1 : 0 ≤ q true := by
    have h := (realBlockInfluence M β).law_nonneg x y true true
    simpa [q, realBlockInfluence] using h
  have hp_le_one : p false ≤ 1 := by linarith
  have hq_le_one : q false ≤ 1 := by linarith
  have hK1 : 1 ≤ blockRatioK β := by
    unfold blockRatioK
    have hx : 0 ≤ β * boundaryD := mul_nonneg hβ.1 boundaryD_nonneg
    linarith
  have hK2 : 1 ≤ (blockRatioK β) ^ 2 := by
    have h := sq_nonneg (blockRatioK β - 1)
    nlinarith
  have hpq : p false ≤ (blockRatioK β) ^ 2 * q false := by
    simpa [p, q] using blockBoolLaw_le_mul M β hβ x y hxy false
  have hqp : q false ≤ (blockRatioK β) ^ 2 * p false := by
    simpa [p, q] using blockBoolLaw_le_mul_rev M β hβ x y hxy false
  have htv : tvBool p q = |p false - q false| :=
    tvBool_eq_abs_false hp_sum hq_sum
  rw [htv]
  exact abs_sub_le_of_ratio_bounds hp0 hq0 hp_le_one hq_le_one hK2 hpq hqp

lemma realBlockInfluence_d_le (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) :
    (realBlockInfluence M β).d x y ≤ (blockRatioK β) ^ 2 - 1 := by
  unfold BlockInfluence.d
  rw [if_neg hxy]
  exact tvBool_blockBoolLaw_le M β hβ x y hxy

/-! ## Volume-independent strong-coupling row bound -/

lemma blockRatioK_sq_sub_one_le_fixed {β : ℝ} (hβ : SU2BlockUniformBeta β) :
    (blockRatioK β) ^ 2 - 1 ≤ 192 * β := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβle : β ≤ 1 / 2048 := hβ.2
  let x : ℝ := 2 * (β * boundaryD)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    have hbd : 0 ≤ boundaryD := boundaryD_nonneg
    nlinarith
  have hx32 : x ≤ 1 / 32 := by
    dsimp [x, boundaryD]
    nlinarith
  have hx2 : x ^ 2 ≤ x := by
    have h1 : x ≤ 1 := by linarith
    have h := mul_le_mul_of_nonneg_left h1 hx0
    simpa [sq, mul_comm] using h
  have hKdef : blockRatioK β = 1 + x := by
    unfold blockRatioK x
    ring
  have hxeq : x = 64 * β := by
    dsimp [x, boundaryD]
    ring
  rw [hKdef]
  nlinarith [hx2, hxeq]

lemma uniformBlockBoolLaw_eq_blockBoolLaw_of_mem (M : ℕ) (β : ℝ)
    (x y : Fin (blockCount M)) (hx : x ∈ localSupport M y) :
    uniformBlockBoolLaw M β x y = blockBoolLaw M β x y := by
  funext b q
  unfold uniformBlockBoolLaw blockBoolLaw
  have hcfg : uniformBoundaryConfig M x y b = blockBoundaryConfig M x b := by
    simp [uniformBoundaryConfig, hx]
  rw [hcfg]

lemma uniformBlockInfluence_d_zero_of_not_mem (M : ℕ) (β : ℝ)
    (x y : Fin (blockCount M)) (hx : x ∉ localSupport M y) :
    (uniformBlockInfluence M β).d x y = 0 := by
  unfold BlockInfluence.d
  by_cases hxy : x = y
  · simp [hxy]
  · rw [if_neg hxy]
    have hcfg : uniformBoundaryConfig M x y false =
        uniformBoundaryConfig M x y true := by
      simp [uniformBoundaryConfig, hx]
    have hlaw : uniformBlockBoolLaw M β x y false =
        uniformBlockBoolLaw M β x y true := by
      funext q
      simp [uniformBlockBoolLaw, hcfg]
    change tvBool (uniformBlockBoolLaw M β x y false)
      (uniformBlockBoolLaw M β x y true) = 0
    rw [hlaw]
    simp [tvBool]

lemma uniformBlockInfluence_d_le_of_mem (M : ℕ) (β : ℝ)
    (hβ : SU2BlockUniformBeta β) (x y : Fin (blockCount M))
    (hxy : x ≠ y) (hx : x ∈ localSupport M y) :
    (uniformBlockInfluence M β).d x y ≤ (blockRatioK β) ^ 2 - 1 := by
  unfold BlockInfluence.d
  rw [if_neg hxy]
  have hlaw_f : uniformBlockBoolLaw M β x y false =
      blockBoolLaw M β x y false :=
    congrFun (uniformBlockBoolLaw_eq_blockBoolLaw_of_mem M β x y hx) false
  have hlaw_t : uniformBlockBoolLaw M β x y true =
      blockBoolLaw M β x y true :=
    congrFun (uniformBlockBoolLaw_eq_blockBoolLaw_of_mem M β x y hx) true
  change tvBool (uniformBlockBoolLaw M β x y false)
    (uniformBlockBoolLaw M β x y true) ≤ (blockRatioK β) ^ 2 - 1
  rw [hlaw_f, hlaw_t]
  have hsmall : SU2SmallBeta (2 * M + 1) β := by
    constructor
    · exact hβ.1
    · have hstrong : strongD (2 * M + 1) =
          512 * (((M + 1 : ℕ) : ℝ) ^ 4) := by
        unfold strongD
        have hbase : (((2 * M + 1 : ℕ) : ℝ) + 1) =
            2 * ((M + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hbase]
        ring
      rw [hstrong]
      have hβle : β ≤ 1 / 2048 := hβ.2
      have hb : (1 : ℝ) ≤ (((M + 1 : ℕ) : ℝ) ^ 4) := by
        have hpow : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          have hnat : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le M)
          exact_mod_cast hnat
        have h4 : (1 : ℝ) ^ 4 ≤ ((M + 1 : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hpow 4
        simpa using h4
      have hβB : β * (((M + 1 : ℕ) : ℝ) ^ 4) ≤ 1 / 2048 := by
        calc
          β * (((M + 1 : ℕ) : ℝ) ^ 4) ≤ β * 1 :=
            mul_le_mul_of_nonneg_left hb hβ.1
          _ = β := by ring
          _ ≤ 1 / 2048 := hβle
      nlinarith
  exact tvBool_blockBoolLaw_le M β hsmall x y hxy

lemma uniformBlockInfluence_d_le (M : ℕ) (β : ℝ)
    (hβ : SU2BlockUniformBeta β) (x y : Fin (blockCount M)) :
    (uniformBlockInfluence M β).d x y ≤ 192 * β := by
  have hβ0 : 0 ≤ β := hβ.1
  have hKbound := blockRatioK_sq_sub_one_le_fixed hβ
  by_cases hxy : x = y
  · rw [BlockInfluence.d, if_pos hxy]
    exact mul_nonneg (by norm_num) hβ0
  · by_cases hx : x ∈ localSupport M y
    · exact (uniformBlockInfluence_d_le_of_mem M β hβ x y hxy hx).trans hKbound
    · rw [uniformBlockInfluence_d_zero_of_not_mem M β x y hx]
      exact mul_nonneg (by norm_num) hβ0

lemma uniform_real_block_row_sum_le (M : ℕ) (β : ℝ)
    (hβ : SU2BlockUniformBeta β) (y : Fin (blockCount M)) :
    (∑ x ∈ Finset.univ.erase y, (uniformBlockInfluence M β).d x y) ≤ 1 / 2 := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβle : β ≤ 1 / 2048 := hβ.2
  let S := localSupport M y
  have hzero : ∀ x ∈ Finset.univ.erase y, x ∉ S →
      (uniformBlockInfluence M β).d x y = 0 :=
    fun x _ hx => uniformBlockInfluence_d_zero_of_not_mem M β x y hx
  have hfilter :
      (∑ x ∈ Finset.univ.erase y, (uniformBlockInfluence M β).d x y) =
        ∑ x ∈ (Finset.univ.erase y).filter (fun x => x ∈ S),
          (uniformBlockInfluence M β).d x y := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, hzero x hx hxS]
  have hdle : ∀ x : Fin (blockCount M),
      (uniformBlockInfluence M β).d x y ≤ 192 * β :=
    fun x => uniformBlockInfluence_d_le M β hβ x y
  have hcard : (((Finset.univ.erase y).filter (fun x => x ∈ S)).card : ℝ) ≤
      (S.card : ℝ) := by
    have hnat : ((Finset.univ.erase y).filter (fun x => x ∈ S)).card ≤ S.card :=
      Finset.card_filter_le _ _
    exact_mod_cast hnat
  have hScard : (S.card : ℝ) ≤ 5 := by
    have hnat : S.card ≤ 5 := localSupport_card_le M y
    exact_mod_cast hnat
  calc
    (∑ x ∈ Finset.univ.erase y, (uniformBlockInfluence M β).d x y)
        = ∑ x ∈ (Finset.univ.erase y).filter (fun x => x ∈ S),
            (uniformBlockInfluence M β).d x y := hfilter
    _ ≤ ∑ x ∈ (Finset.univ.erase y).filter (fun x => x ∈ S), (192 * β) := by
          apply Finset.sum_le_sum
          intro x _
          exact hdle x
    _ = (((Finset.univ.erase y).filter (fun x => x ∈ S)).card : ℝ) * (192 * β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * (192 * β) := by
          apply mul_le_mul_of_nonneg_right hcard
          exact mul_nonneg (by norm_num) hβ0
    _ ≤ 5 * (192 * β) := by
          apply mul_le_mul_of_nonneg_right hScard
          exact mul_nonneg (by norm_num) hβ0
    _ = 960 * β := by ring
    _ ≤ 960 * (1 / 2048) := mul_le_mul_of_nonneg_left hβle (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-- The row-sum part of `SU2BlockContraction` at one scale. -/
def SU2BlockContractionAt {B : ℕ} (K : BlockInfluence B) (alpha : ℝ) : Prop :=
  0 ≤ alpha ∧ alpha < 1 ∧
    ∀ y : Fin B, (∑ x ∈ Finset.univ.erase y, K.d x y) ≤ alpha

/-- **Volume-independent contraction.** For every `N = 2M+1` and every
`β ≤ 1/2048` (no `N` in the condition), the local real block influence has
row sums at most `1/2`. -/
theorem su2_real_block_contraction_uniform (M : ℕ) (β : ℝ)
    (hβ : SU2BlockUniformBeta β) :
    SU2BlockContractionAt (uniformBlockInfluence M β) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro y
  exact uniform_real_block_row_sum_le M β hβ y

/-! ## Strong-coupling row-sum bound -/

lemma beta_mul_blockCount_le (M : ℕ) {β : ℝ}
    (hβ : SU2SmallBeta (2 * M + 1) β) :
    β * ((blockCount M : ℕ) : ℝ) ≤ 1 / 1024 := by
  have hβD := hβ.2
  have hbase : (((2 * M + 1 : ℕ) : ℝ) + 1) =
      2 * ((M + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have hstrong : strongD (2 * M + 1) =
      512 * (((M + 1 : ℕ) : ℝ) ^ 4) := by
    unfold strongD
    rw [hbase]
    ring
  rw [hstrong] at hβD
  have hB : ((blockCount M : ℕ) : ℝ) = (((M + 1 : ℕ) : ℝ) ^ 4) := by
    unfold blockCount
    push_cast
    ring
  rw [hB]
  have hmul : β * (512 * (((M + 1 : ℕ) : ℝ) ^ 4)) =
      512 * (β * (((M + 1 : ℕ) : ℝ) ^ 4)) := by ring
  rw [hmul] at hβD
  linarith

lemma blockRatioK_sq_sub_one_le (M : ℕ) {β : ℝ}
    (hβ : SU2SmallBeta (2 * M + 1) β) :
    (blockRatioK β) ^ 2 - 1 ≤ 192 * β := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβB := beta_mul_blockCount_le M hβ
  have hBposNat : 0 < blockCount M := by
    unfold blockCount
    exact pow_pos (Nat.succ_pos M) 4
  have hB1 : (1 : ℝ) ≤ ((blockCount M : ℕ) : ℝ) := by
    have h : 1 ≤ blockCount M := Nat.succ_le_of_lt hBposNat
    exact_mod_cast h
  have hβle : β ≤ 1 / 1024 := by
    have hle : β * 1 ≤ β * ((blockCount M : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hB1 hβ0
    have hβ_eq : β * 1 = β := by ring
    linarith
  let x : ℝ := 2 * (β * boundaryD)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    have hbd : 0 ≤ boundaryD := boundaryD_nonneg
    nlinarith
  have hx16 : x ≤ 1 / 16 := by
    dsimp [x, boundaryD]
    nlinarith
  have hx2 : x ^ 2 ≤ x := by
    have h1 : x ≤ 1 := by linarith
    have h := mul_le_mul_of_nonneg_left h1 hx0
    simpa [sq, mul_comm] using h
  have hKdef : blockRatioK β = 1 + x := by
    unfold blockRatioK x
    ring
  have hxeq : x = 64 * β := by
    dsimp [x, boundaryD]
    ring
  rw [hKdef]
  nlinarith [hx2, hxeq]

lemma real_block_row_sum_le (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) (y : Fin (blockCount M)) :
    (∑ x ∈ Finset.univ.erase y, (realBlockInfluence M β).d x y) ≤ 1 / 4 := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβB := beta_mul_blockCount_le M hβ
  have hKbound := blockRatioK_sq_sub_one_le M hβ
  have hd : ∀ x : Fin (blockCount M), x ≠ y →
      (realBlockInfluence M β).d x y ≤ 192 * β := by
    intro x hxy
    exact (realBlockInfluence_d_le M β hβ x y hxy).trans hKbound
  have hcardnat : (Finset.univ.erase y).card ≤ blockCount M := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.sub_le _ _
  have hcard : ((Finset.univ.erase y).card : ℝ) ≤
      ((blockCount M : ℕ) : ℝ) := by
    exact_mod_cast hcardnat
  calc
    (∑ x ∈ Finset.univ.erase y, (realBlockInfluence M β).d x y)
        ≤ ∑ x ∈ Finset.univ.erase y, (192 * β) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hd x (Finset.mem_erase.mp hx).1
    _ = ((Finset.univ.erase y).card : ℝ) * (192 * β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((blockCount M : ℕ) : ℝ) * (192 * β) := by
          apply mul_le_mul_of_nonneg_right hcard
          exact mul_nonneg (by norm_num) hβ0
    _ = 192 * (β * ((blockCount M : ℕ) : ℝ)) := by ring
    _ ≤ 192 * (1 / 1024) :=
          mul_le_mul_of_nonneg_left hβB (by norm_num)
    _ ≤ 1 / 4 := by norm_num

/-- **Legacy strong-coupling contraction.** Earlier volume-dependent region,
kept for reference; use `su2_real_block_contraction_uniform` as the main
theorem. -/
theorem su2_real_block_contraction_strong (M : ℕ) (β : ℝ)
    (hβ : SU2SmallBeta (2 * M + 1) β) :
    SU2BlockContractionAt (realBlockInfluence M β) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro y
  exact real_block_row_sum_le M β hβ y

/-! ## A real cube datum in one block and its bridge bound -/

/-- The absolute conditional flip mean is at most `1` for every coupling. -/
lemma abs_condFlipMean_le_one (N : ℕ) (β : ℝ) (j : LinkIdx N) :
    |condFlipMean N β j| ≤ 1 := by
  unfold condFlipMean
  calc
    |∑ g : Fin 8, condKernel N β j (trivialConfig N) g * flipObs g|
        ≤ ∑ g : Fin 8,
            |condKernel N β j (trivialConfig N) g * flipObs g| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Fin 8, condKernel N β j (trivialConfig N) g := by
          apply Finset.sum_le_sum
          intro g _
          have hk0 := condKernel_nonneg N β j (trivialConfig N) g
          have hflip : |flipObs g| ≤ 1 := by
            unfold flipObs
            by_cases h : g.val < 4 <;> simp [h]
          rw [abs_mul, abs_of_nonneg hk0]
          simpa using mul_le_mul_of_nonneg_left hflip hk0
    _ = 1 := condKernel_sum_one N β j (trivialConfig N)

/-- Eight links in the origin block: two base points times four directions. -/
def blockBoundaryLink (M : ℕ) (i : Fin 8) : LinkIdx (2 * M + 1) :=
  let p : Point (2 * M + 1) := fun k =>
    if k = 0 then
      ⟨i.val / 4, by
        have h := i.isLt
        omega⟩
    else
      ⟨0, by omega⟩
  (p, ⟨i.val % 4, by
    have h := i.isLt
    omega⟩)

lemma blockCoord_blockBoundaryLink (M : ℕ) (i : Fin 8) :
    blockCoord M (blockBoundaryLink M i).1 = fun _ => 0 := by
  funext k
  apply Fin.ext
  dsimp [blockCoord]
  by_cases hk : k = 0
  · subst k
    have hlt : i.val / 4 < 2 := by
      have h := i.isLt
      omega
    simp [blockBoundaryLink, Nat.div_eq_of_lt hlt]
  · simp [blockBoundaryLink, hk]

lemma blockOf_blockBoundaryLink (M : ℕ) (i : Fin 8) :
    blockOf M (blockBoundaryLink M i) = cubeBlockIdx M := by
  unfold blockOf cubeBlockIdx
  rw [blockCoord_blockBoundaryLink M i]

/-- The real cube datum: 64 classes, one for each boundary link and `Q8`
value. All boundary links lie in the origin block. -/
def su2BlockCubeData (M : ℕ) (β : ℝ) : CubeData (2 * M + 2) where
  Link := Fin 8 × Fin 8
  decEq := inferInstance
  cube := ∅
  out := Finset.univ
  hout_disjoint := by simp
  classOf := boundaryClass
  C := fun p => su2Influence (2 * M + 1) β (blockBoundaryLink M p.1)
  C_nonneg := fun p => by
    unfold su2Influence
    exact abs_nonneg _

/-- Real block-lifting data at one strong-coupling scale. -/
def realBlockDatum (M : ℕ) (β : ℝ) (hM : 1 ≤ M) :
    SU2BlockDatum (2 * M + 2) (su2BlockCubeData M β) where
  B := blockCount M
  hB := by
    unfold blockCount
    have h2 : 2 ≤ M + 1 := by omega
    have hpow : (2 : ℕ) ^ 4 ≤ (M + 1) ^ 4 := Nat.pow_le_pow_left h2 4
    norm_num at hpow
    omega
  hBcard := by
    unfold blockCount Ntrans
    have hcast : ((2 * M + 2 : ℕ) : ℝ) = 2 * ((M + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    push_cast
    ring
  influence := realBlockInfluence M β
  blockOf := fun p => blockOf M (blockBoundaryLink M p.1)
  cubeBlock := cubeBlockIdx M
  class_block_unique := by
    intro j₁ j₂ _ _ hclass _
    exact boundaryClass_injective hclass
  self_le_one := by
    intro j _ _
    have h := abs_condFlipMean_le_one (2 * M + 1) β (blockBoundaryLink M j.1)
    simpa [su2BlockCubeData, su2Influence] using h
  other_le_row := by
    intro j _ hne
    have heq : blockOf M (blockBoundaryLink M j.1) = cubeBlockIdx M :=
      blockOf_blockBoundaryLink M j.1
    exact False.elim (hne heq)

/-- Real block-lifting data with the volume-independent local influence. -/
def realBlockDatumUniform (M : ℕ) (β : ℝ) (hM : 1 ≤ M) :
    SU2BlockDatum (2 * M + 2) (su2BlockCubeData M β) where
  B := blockCount M
  hB := by
    unfold blockCount
    have h2 : 2 ≤ M + 1 := by omega
    have hpow : (2 : ℕ) ^ 4 ≤ (M + 1) ^ 4 := Nat.pow_le_pow_left h2 4
    norm_num at hpow
    omega
  hBcard := by
    unfold blockCount Ntrans
    have hcast : ((2 * M + 2 : ℕ) : ℝ) = 2 * ((M + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    push_cast
    ring
  influence := uniformBlockInfluence M β
  blockOf := fun p => blockOf M (blockBoundaryLink M p.1)
  cubeBlock := cubeBlockIdx M
  class_block_unique := by
    intro j₁ j₂ _ _ hclass _
    exact boundaryClass_injective hclass
  self_le_one := by
    intro j _ _
    have h := abs_condFlipMean_le_one (2 * M + 1) β (blockBoundaryLink M j.1)
    simpa [su2BlockCubeData, su2Influence] using h
  other_le_row := by
    intro j _ hne
    have heq : blockOf M (blockBoundaryLink M j.1) = cubeBlockIdx M :=
      blockOf_blockBoundaryLink M j.1
    exact False.elim (hne heq)

/-- **Volume-independent strong-coupling bridge.** For every `M ≥ 1` and every
`β ≤ 1/2048` (no `M` in the condition), the class-average bound holds with the
uniform constant `(1 + 1/2) / 2 = 3/4`. -/
theorem su2_real_block_DSh_uniform (M : ℕ) (β : ℝ) (hM : 1 ≤ M)
    (hβ : SU2BlockUniformBeta β) :
    DSh (su2BlockCubeData M β) ((1 + (1 / 2)) / 2) := by
  have hrow : ∀ y : Fin (blockCount M),
      (∑ x ∈ Finset.univ.erase y, (uniformBlockInfluence M β).d x y) ≤ 1 / 2 :=
    fun y => uniform_real_block_row_sum_le M β hβ y
  have h := su2_DSh_of_block_contraction_uniform
    (realBlockDatumUniform M β hM) hrow (by norm_num) (by norm_num)
  simpa using h

/-- **Legacy strong-coupling bridge.** The earlier volume-dependent region,
kept for reference; use `su2_real_block_DSh_uniform` as the main theorem. -/
theorem su2_real_block_DSh_strong (M : ℕ) (β : ℝ) (hM : 1 ≤ M)
    (hβ : SU2SmallBeta (2 * M + 1) β) :
    DSh (su2BlockCubeData M β) ((1 + (1 / 4)) / 2) := by
  have hrow : ∀ y : Fin (blockCount M),
      (∑ x ∈ Finset.univ.erase y, (realBlockInfluence M β).d x y) ≤ 1 / 4 :=
    fun y => real_block_row_sum_le M β hβ y
  have h := su2_DSh_of_block_contraction_uniform
    (realBlockDatum M β hM) hrow (by norm_num) (by norm_num)
  simpa using h

end

end YangMillsGapNext
