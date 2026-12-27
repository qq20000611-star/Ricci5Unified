import Ricci5.KummerA1PathInverse

/-! # Dependence of the Volterra solution on coefficients and the source -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

theorem SmallPath.difference {M : CoeffPath} (m : SmallPath M)
    {L : CoeffPath} (l : SmallPath L) (v w : VecPath) :
    ‖solution M v - solution L w‖ ≤ 2 * (‖v-w‖ + 4 * ‖M-L‖ * ‖solution L w‖)
    := by
  let A := solution M v
  let B := solution L w
  let r := (v-w) + system (M-L) B
  have e : solution M r = A-B := by
    apply m.eq_solution.mpr
    change A-B = (v-w) + system (M-L) B + system M (A-B)
    rw [map_sub,map_sub,sub_apply]
    have a : A = v + system M A := m.integral v
    have b : B = w + system L B := l.integral w
    linear_combination (norm:=abel) a - b
  have g := m.bound r
  rw [e] at g
  refine g.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (norm_add_le _ _).trans (add_le_add le_rfl (drive_bound (M-L) B))

theorem smooth_solution {M : Y → CoeffPath} {v : Y → VecPath} {z : Y}
    (m : SmallPath (M z)) (h : ContDiffAt ℝ ∞ M z) (g : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun x => solution (M x) (v x)) z := by
  have e : ContDiff ℝ ∞ system := @ContinuousLinearMap.contDiff ℝ CoeffPath
    (VecPath →L[ℝ] VecPath) _ _ _ _ _ ∞ system
  have q : ContDiffAt ℝ ∞ (fun x => volterraOp (M x)) z :=
    contDiffAt_const.sub (e.contDiffAt.comp z h)
  exact (m.invertible.contDiffAt_map_inverse.comp z q).clm_apply g

end Ricci5.Kummer.AxisChart
