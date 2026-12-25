import GapNext.SU2Boundary

/-!
# Block influence and the bridge to the class-average bound

This file starts the route past strong coupling from the OpenAI follow-up in
`arm-notes.md`. It defines a block influence `d_k(x,y)` as a total-variation
change in the conditional law of block `y` when the boundary datum of block `x`
changes. It names the contraction condition `SU2BlockContraction` as an
explicit hypothesis and proves the bridge to the class-average bound `DSh`.

The bridge uses a block count `B` with `B = N_n = (n/2)^4` (the block scale is
`R = 2`). Each class has at most one link in each block. For a fixed class, the
one link in the cube block can have influence at most `1`; each of the other
`B - 1` links is bounded by the block row sum `alpha`. Thus the class sum is at
most `1 + (B - 1) alpha = blockAlpha B alpha * B`, with

`blockAlpha B alpha = (1 + (B - 1) alpha) / B`.

For `2 <= B` and `alpha < 1`, `blockAlpha B alpha < 1`. At the tuning level,
`B_k >= 2` gives the uniform constant `(1 + alpha) / 2`, also below `1`.

The small-`beta` restriction of `SU2Boundary.lean` is not removed here. The
block contraction hypothesis for the actual SU(2) Wilson measure at crossover
and weak coupling is open research.
-/

namespace YangMillsGapNext

open scoped BigOperators

noncomputable section

/-- Total variation distance for two probability laws on `Bool`. -/
def tvBool (p q : Bool → ℝ) : ℝ :=
  (1 / 2) * (|p false - q false| + |p true - q true|)

lemma tvBool_nonneg (p q : Bool → ℝ) : 0 ≤ tvBool p q := by
  unfold tvBool
  have h1 := abs_nonneg (p false - q false)
  have h2 := abs_nonneg (p true - q true)
  nlinarith

/-- A finite-state conditional law of block `y` when block `x`'s boundary datum
is set to `b : Bool`. The block count is `B`. -/
structure BlockInfluence (B : ℕ) where
  law : Fin B → Fin B → Bool → Bool → ℝ
  law_nonneg : ∀ x y b s, 0 ≤ law x y b s
  law_sum_one : ∀ x y b, law x y b false + law x y b true = 1

/-- The block influence `d(x,y)`: total-variation change in the conditional
law of block `y` when block `x`'s boundary datum changes from `false` to
`true`. For `x = y` we set `d(x,x) = 0` by convention. -/
def BlockInfluence.d {B : ℕ} (K : BlockInfluence B) (x y : Fin B) : ℝ :=
  if x = y then 0 else tvBool (K.law x y false) (K.law x y true)

lemma BlockInfluence.d_nonneg {B : ℕ} (K : BlockInfluence B) (x y : Fin B) :
    0 ≤ K.d x y := by
  unfold BlockInfluence.d
  by_cases h : x = y
  · simp [h]
  · simp [h, tvBool_nonneg]

/-- Block-lifting data for a cube datum. `B` is the number of blocks and equals
`N_n = (n/2)^4`. Each class has at most one link in each block. The link in the
cube block has coefficient at most `1`; a link in another block is bounded by
that block's off-diagonal row sum. -/
structure SU2BlockDatum (n : ℕ) (D : CubeData n) where
  B : ℕ
  hB : 2 ≤ B
  hBcard : (B : ℝ) = Ntrans n
  influence : BlockInfluence B
  blockOf : D.Link → Fin B
  cubeBlock : Fin B
  class_block_unique : ∀ {j₁ j₂ : D.Link}, j₁ ∈ D.out → j₂ ∈ D.out →
    D.classOf j₁ = D.classOf j₂ → blockOf j₁ = blockOf j₂ → j₁ = j₂
  self_le_one : ∀ j ∈ D.out, blockOf j = cubeBlock → D.C j ≤ 1
  other_le_row : ∀ j ∈ D.out, blockOf j ≠ cubeBlock →
    D.C j ≤ ∑ x ∈ Finset.univ.erase (blockOf j),
      influence.d x (blockOf j)

/-- A family of block-lifting data at every scale of a tuning. -/
structure SU2BlockSystem (F : TuningFamily) where
  block : ∀ k : ℕ, SU2BlockDatum (F.n k) (F.data k)

/-- The block contraction hypothesis, named explicitly: a uniform row-sum
bound `alpha < 1` for the block influence matrix, at every scale. -/
def SU2BlockContraction (F : TuningFamily) (S : SU2BlockSystem F) (alpha : ℝ) :
    Prop :=
  0 ≤ alpha ∧ alpha < 1 ∧
    ∀ k : ℕ, ∀ y : Fin (S.block k).B,
      (∑ x ∈ Finset.univ.erase y, (S.block k).influence.d x y) ≤ alpha

/-- The class constant computed from `alpha` and the block count `B`:
`(1 + (B - 1) alpha) / B`. -/
noncomputable def blockAlpha (B : ℕ) (alpha : ℝ) : ℝ :=
  (1 + ((B : ℝ) - 1) * alpha) / (B : ℝ)

lemma blockAlpha_lt_one {B : ℕ} (hB : 2 ≤ B) {alpha : ℝ} (ha : alpha < 1) :
    blockAlpha B alpha < 1 := by
  unfold blockAlpha
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hB)
  have hBgt : (1 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [div_lt_one hBpos]
  have hBm1 : 0 < (B : ℝ) - 1 := by linarith
  have h := mul_lt_mul_of_pos_left ha hBm1
  linarith

lemma blockAlpha_nonneg {B : ℕ} (hB : 2 ≤ B) {alpha : ℝ} (ha : 0 ≤ alpha) :
    0 ≤ blockAlpha B alpha := by
  unfold blockAlpha
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hB)
  apply div_nonneg _ (le_of_lt hBpos)
  have hBgt : (1 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hB)
  nlinarith

lemma blockAlpha_le_uniform {B : ℕ} (hB : 2 ≤ B) {alpha : ℝ} (ha : alpha ≤ 1) :
    blockAlpha B alpha ≤ (1 + alpha) / 2 := by
  unfold blockAlpha
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hB)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [div_le_div_iff₀ hBpos h2pos]
  have hBge : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  nlinarith

lemma block_self_card_le {n : ℕ} {D : CubeData n} (S : SU2BlockDatum n D)
    (c : Fin 64) :
    (D.out.filter (fun j => D.classOf j = c ∧ S.blockOf j = S.cubeBlock)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact S.class_block_unique ha.1 hb.1 (ha.2.1.trans hb.2.1.symm)
    (ha.2.2.trans hb.2.2.symm)

lemma block_other_card_le {n : ℕ} {D : CubeData n} (S : SU2BlockDatum n D)
    (c : Fin 64) :
    (D.out.filter (fun j => D.classOf j = c ∧ S.blockOf j ≠ S.cubeBlock)).card ≤
      S.B - 1 := by
  classical
  let s := D.out.filter (fun j => D.classOf j = c ∧ S.blockOf j ≠ S.cubeBlock)
  let f : {x // x ∈ s} → {y : Fin S.B // y ≠ S.cubeBlock} := fun x =>
    ⟨S.blockOf x.1, (Finset.mem_filter.mp x.2).2.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hval : S.blockOf a.1 = S.blockOf b.1 := congrArg Subtype.val hab
    apply S.class_block_unique
    · exact (Finset.mem_filter.mp a.2).1
    · exact (Finset.mem_filter.mp b.2).1
    · exact (Finset.mem_filter.mp a.2).2.1.trans
        (Finset.mem_filter.mp b.2).2.1.symm
    · exact hval
  have hcard := Fintype.card_le_of_injective f hf
  have hleft : Fintype.card {x // x ∈ s} = s.card := by simp
  have hright : Fintype.card {y : Fin S.B // y ≠ S.cubeBlock} = S.B - 1 := by
    simp
  rw [hleft, hright] at hcard
  exact hcard

/-- **Bridge lemma (single scale).** If the block row sums are at most `alpha`,
then every class sum is at most `blockAlpha B alpha * N_n`. -/
theorem su2_DSh_of_block_contraction {n : ℕ} {D : CubeData n}
    (S : SU2BlockDatum n D) {alpha : ℝ}
    (hrow : ∀ y : Fin S.B,
      (∑ x ∈ Finset.univ.erase y, S.influence.d x y) ≤ alpha)
    (halpha0 : 0 ≤ alpha) :
    DSh D (blockAlpha S.B alpha) := by
  intro c
  classical
  let sSelf := D.out.filter (fun j => D.classOf j = c ∧ S.blockOf j = S.cubeBlock)
  let sOther := D.out.filter (fun j => D.classOf j = c ∧ S.blockOf j ≠ S.cubeBlock)
  have hself : (∑ j ∈ sSelf, D.C j) ≤ 1 := by
    have hC : ∀ j ∈ sSelf, D.C j ≤ 1 := by
      intro j hj
      have hm := Finset.mem_filter.mp hj
      exact S.self_le_one j hm.1 hm.2.2
    calc
      (∑ j ∈ sSelf, D.C j) ≤ ∑ j ∈ sSelf, (1 : ℝ) :=
        Finset.sum_le_sum (fun j hj => hC j hj)
      _ = (sSelf.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 := by
        have hc := block_self_card_le S c
        exact_mod_cast hc
  have hother : (∑ j ∈ sOther, D.C j) ≤
      ((S.B - 1 : ℕ) : ℝ) * alpha := by
    have hC : ∀ j ∈ sOther, D.C j ≤ alpha := by
      intro j hj
      have hm := Finset.mem_filter.mp hj
      have hle := S.other_le_row j hm.1 hm.2.2
      exact hle.trans (hrow (S.blockOf j))
    calc
      (∑ j ∈ sOther, D.C j) ≤ ∑ j ∈ sOther, alpha :=
        Finset.sum_le_sum (fun j hj => hC j hj)
      _ = (sOther.card : ℝ) * alpha := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.B - 1 : ℕ) : ℝ) * alpha := by
        have hc := block_other_card_le S c
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) halpha0
  have hsplit : D.classInfluence c =
      (∑ j ∈ sSelf, D.C j) + (∑ j ∈ sOther, D.C j) := by
    unfold CubeData.classInfluence
    let s := D.out.filter (fun j => D.classOf j = c)
    calc
      (∑ j ∈ s, D.C j) =
          (∑ j ∈ s.filter (fun j => S.blockOf j = S.cubeBlock), D.C j) +
          (∑ j ∈ s.filter (fun j => ¬ S.blockOf j = S.cubeBlock), D.C j) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      _ = (∑ j ∈ sSelf, D.C j) + (∑ j ∈ sOther, D.C j) := by
        congr 1
        · apply Finset.sum_congr _ _
          · ext j
            simp [s, sSelf, Finset.filter_filter]
          · intro j hj; rfl
        · apply Finset.sum_congr _ _
          · ext j
            simp [s, sOther, Finset.filter_filter]
          · intro j hj; rfl
  have hbound : D.classInfluence c ≤
      1 + ((S.B : ℝ) - 1) * alpha := by
    have hcast : ((S.B - 1 : ℕ) : ℝ) = (S.B : ℝ) - 1 := by
      have hB1 : 1 ≤ S.B := le_trans (by norm_num : (1 : ℕ) ≤ 2) S.hB
      rw [Nat.cast_sub hB1]
      norm_num
    rw [hsplit]
    calc
      (∑ j ∈ sSelf, D.C j) + (∑ j ∈ sOther, D.C j)
          ≤ 1 + ((S.B - 1 : ℕ) : ℝ) * alpha :=
        add_le_add hself hother
      _ = 1 + ((S.B : ℝ) - 1) * alpha := by rw [hcast]
  have heq : 1 + ((S.B : ℝ) - 1) * alpha =
      blockAlpha S.B alpha * (S.B : ℝ) := by
    unfold blockAlpha
    have hBpos : (0 : ℝ) < (S.B : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) S.hB)
    field_simp [ne_of_gt hBpos]
  rw [heq, S.hBcard] at hbound
  exact hbound

/-- **Conditional tuning theorem.** Under `SU2BlockContraction` with constant
`alpha < 1` and a scale bound `n_k a_k <= l`, the class-average constant is the
uniform value `(1 + alpha) / 2 < 1`. Thus `OneCubeEstimate` follows. -/
theorem oneCubeEstimate_of_block_contraction
    (F : TuningFamily) (S : SU2BlockSystem F)
    (alpha : ℝ) (hcontract : SU2BlockContraction F S alpha)
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hscale : ∀ k : ℕ, (F.n k : ℝ) * F.a k ≤ ℓ) :
    OneCubeEstimate F := by
  have hα0 : 0 ≤ alpha := hcontract.1
  have hα1 : alpha < 1 := hcontract.2.1
  have hrow : ∀ k : ℕ, ∀ y : Fin (S.block k).B,
      (∑ x ∈ Finset.univ.erase y, (S.block k).influence.d x y) ≤ alpha :=
    hcontract.2.2
  have hD : ∀ k : ℕ, DSh (F.data k) ((1 + alpha) / 2) := by
    intro k
    have hk := su2_DSh_of_block_contraction (S.block k) (hrow k) hα0
    have hle : blockAlpha (S.block k).B alpha ≤ (1 + alpha) / 2 :=
      blockAlpha_le_uniform (S.block k).hB (le_of_lt hα1)
    exact DSh_mono (F.data k) hle hk
  have hα0u : 0 < (1 + alpha) / 2 := by nlinarith
  have hα1u : (1 + alpha) / 2 < 1 := by nlinarith
  exact oneCubeEstimate_of_uniform_bounds F ((1 + alpha) / 2) ℓ
    hα0u hα1u hℓ hD hscale

/-- The same conditional theorem stated at one scale. -/
theorem su2_DSh_of_block_contraction_uniform {n : ℕ} {D : CubeData n}
    (S : SU2BlockDatum n D) {alpha : ℝ}
    (hrow : ∀ y : Fin S.B,
      (∑ x ∈ Finset.univ.erase y, S.influence.d x y) ≤ alpha)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    DSh D ((1 + alpha) / 2) := by
  have h := su2_DSh_of_block_contraction S hrow halpha0
  have hle := blockAlpha_le_uniform S.hB (le_of_lt halpha1)
  exact DSh_mono D hle h

end

end YangMillsGapNext
