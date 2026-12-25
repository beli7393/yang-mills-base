import Mathlib

/-!
# First missing lemma: the one-box pressure bound

This file starts the first missing lemma in `report/gaps-next.md`: the
one-box pressure bound for the Anaxia `4Y-M` route to the Yang--Mills mass gap.
The base box has side `T_* = 1012`. On the base coupling window
`0 ≤ b ≤ 1/3`, the target is

`X(1012; b) ≤ x_* = 1/28684`.

The hard analytic input is the one-cube Dobrushin--Shlosman/star estimate. It
is isolated here as `OneBoxOneCubeBound X ψ`: the base-box pressure `X 0 b` is
dominated by a star-bound function `ψ`. The theorem below proves the exact
reduction from that estimate and the numeric star bound `StarBoundOK ψ` to the
base-box certificate. It does not prove the estimate for the 4D SU(2) lattice
pressure; that is the remaining analytic step. The paper's actual cube estimate
`D(n, α)` is stated in `GapNext.OneCube` as `OneCubeEstimate`.
-/

namespace YangMillsGapNext

/-- Side `T_*` of the base box. -/
def boxSide : ℕ := 1012

/-- Top of the certified base coupling window. -/
noncomputable def betaTop : ℝ := 1 / 3

/-- Pressure threshold `x_*`, using `x_* ≥ 1/28684`. -/
noncomputable def xStar : ℝ := 1 / 28684

/-- A family `X n b`: pressure of the box of side `T_* · 2^n` at coupling `b`. -/
abbrev PressureFamily := ℕ → ℝ → ℝ

/-- The base-box pressure certificate `X(1012; b) ≤ x_*` on `0 ≤ b ≤ 1/3`. -/
def BaseBoxCertificate (X : PressureFamily) : Prop :=
  ∀ b : ℝ, 0 ≤ b → b ≤ betaTop → X 0 b ≤ xStar

/-- The base-box one-cube dominance placeholder: on the base window, the
base-box pressure is dominated by a star-bound function `ψ`. Renamed from the
earlier `OneCubeEstimate`, which now names the paper's `D(n, α)` in
`GapNext.OneCube`. -/
def OneBoxOneCubeBound (X : PressureFamily) (ψ : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → b ≤ betaTop → X 0 b ≤ ψ b

/-- The numeric star bound on the base window: `ψ(b) ≤ x_* = 1/28684`. -/
def StarBoundOK (ψ : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → b ≤ betaTop → ψ b ≤ xStar

/-- **One-box pressure bound.** The first missing lemma of
`report/gaps-next.md`. If the base-box dominance bound `OneBoxOneCubeBound X ψ`
holds and the star bound `ψ(b) ≤ 1/28684` holds on `0 ≤ b ≤ 1/3`, then the
base-box certificate `X(1012; b) ≤ 1/28684` holds on that window.

This closes only the reduction. The paper's cube estimate `D(n, α)` for the
actual 4D SU(2) lattice pressure remains open. -/
theorem onebox_pressure_bound
    (X : PressureFamily) (ψ : ℝ → ℝ)
    (hcube : OneBoxOneCubeBound X ψ) (hstar : StarBoundOK ψ) :
    BaseBoxCertificate X := by
  intro b hb0 hb
  exact (hcube b hb0 hb).trans (hstar b hb0 hb)

end YangMillsGapNext
