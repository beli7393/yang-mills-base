import GapNext.OneCube

/-!
# Route A: small-lattice forest-gauge failure check

The massless Gaussian quadratic model of the forest gauge (hexagon:2610.00341v3,
Proposition 64, pp. 34--35) on a one-dimensional cube `V = {0, 1}` with `n = 2`
has Dirichlet Laplacian `L_2 = [[2,-1],[-1,2]]`. At mass `t = 0`, `K_c / N_2 = 1`,
so `D(2, α)` forces `α ≥ 1`. This file records the finite obstruction.
-/

namespace YangMillsGapNext

/-- Toy cube data with one outside link of coefficient `1` and one class.
For `n = 2`, `Ntrans 2 = 1`, so `DSh` forces `1 ≤ α`. -/
def forestToyData : CubeData 2 where
  Link := Unit
  decEq := inferInstance
  cube := ∅
  out := {()}
  hout_disjoint := by simp
  classOf := fun _ => 0
  C := fun _ => 1
  C_nonneg := by intro j; norm_num

/-- **Route A finite check.** The massless forest-gauge toy data does not
satisfy `D(2, α)` for any `α < 1`. -/
theorem forestToy_fails_DSh {α : ℝ} (hα : α < 1) : ¬ DSh forestToyData α := by
  intro hD
  have hc : (1 : ℝ) ≤ α := by
    have h0 := hD 0
    simp [CubeData.classInfluence, forestToyData, Ntrans] at h0
    linarith
  linarith

/-- At `α = 1` the toy data meets the formal inequality, showing that the
obstruction is exactly the strict constant `α < 1`. -/
theorem forestToy_holds_at_one : DSh forestToyData 1 := by
  intro c
  by_cases hc : (0 : Fin 64) = c
  · simp [CubeData.classInfluence, forestToyData, Ntrans, hc]
  · simp [CubeData.classInfluence, forestToyData, Ntrans, hc]

end YangMillsGapNext
