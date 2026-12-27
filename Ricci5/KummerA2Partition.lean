import Ricci5.KummerA2Window

/-! # A heat packet and a positive approximate identity with the same normalization -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def K := heat cut
def R := heat edge
def μ₀ := ∫ z, R z
theorem bandK : Band K := cut_lag.heat
theorem bandR : Band R := edge_lag.heat

theorem edge_support {z : Y} (e : z.1 ≤ 1 ∨ 3 ≤ z.1) : R z = 0 := by
  simp [R,heat_apply,edge_zero e]
theorem edge_nn (z : Y) : 0 ≤ R z := by
  by_cases e : z.1 ≤ 1
  · rw [edge_support (.inl e)]
  have t : 0 < z.1 := by linarith
  rw [R,heat_apply]
  exact mul_nonneg (mul_nonneg edge.nonneg (Real.rpow_pos_of_pos t _).le) (Real.exp_pos _).le

theorem mass_pos : 0 < μ₀ := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(2,0)) bandR.smooth.continuous
    (bandR.rapid.integrable bandR.smooth.continuous.measurable) edge_nn
  rw [R,heat_apply,edge.one_of_mem_closedBall (by simp [Metric.mem_closedBall,edge])]
  simp only [one_mul,power,gaussian]
  positivity

theorem packet_identity (z : Y) :
    pd none K z - lap K z = (4*2^5) * R (δ 2 z) - R z := by
  rw [K,heat_identity cut_lag]
  by_cases t : 0 ≤ z.1
  · rw [mul_assoc,R,heat_double t,heat_apply,cut_diff,heat_apply]
    ring
  rw [edge_support (show (δ 2 z).1 ≤ 1 ∨ 3 ≤ (δ 2 z).1 by
      left; change 2^2 * z.1 ≤ 1; linarith),
    edge_support (Or.inl (show z.1 ≤ 1 by linarith))]
  rw [cut_lag.derivative.heat.supported z (fun e => t (window_pos e).le)]
  ring

end Ricci5.Kummer.AxisHeat
