import Ricci5.KummerB4InteriorPowers

/-! # Shellwise cost in the exact moving moment -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

theorem pair_l : p.l*p.omega ≤ p.s^2*p.slack := by shell_power p
theorem pair_sq : p.omega*p.omega ≤ p.s^2*p.slack := by shell_power p
theorem pair_time : p.l^2*p.omega ≤ p.s^2*p.slack := by shell_power p
theorem pair_ale (t : p.Outside) : p.D ≤ 3*(p.s^2*p.slack) := by
  have h := p.log_lower t
  have x : p.cone ≤ p.s^2*p.slack := by shell_power p
  have y : p.ale ≤ p.s^2*p.slack := by shell_power p
  have z : p.shift ≤ p.s^2*p.slack := by shell_power p
  rw [D,dh]; linarith

theorem pair_shell (t : p.Outside) : p.omega ≤ p.s^2*p.slack := by
  have h := p.log_lower t; shell_power p

theorem pair_axis (t : p.Outside) : p.axis ≤ 2*(p.s^2*p.slack) := by
  have h := p.log_lower t
  have x : p.l^2*p.m ≤ p.s^2*p.slack := by shell_power p
  have y : p.s*p.shift ≤ p.s^2*p.slack := by shell_power p
  rw [axis,two_mul]
  exact add_le_add x ((mul_le_mul_of_nonneg_right p.gauge_le p.shift_pos.le).trans y)

theorem outer_cost {α β : ℝ} (hα : α ≤ 1/40) (hβ : β ≤ 1/40)
    (t : p.Outer) : p.omega ≤ p.s^2*(p.gain*p.tail α β) := by
  have h := p.log_lower t
  have b : p.omega ≤ p.s^2*(p.gain*p.s^(21/20:ℝ)) := by shell_power p
  have := p.gain_pos
  apply b.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge p.s0 p.unit (by linarith : 1+α+β ≤ 21/20))
    p.gain_pos.le) (sq_nonneg _)

theorem outer_is_outside (t : p.Outer) : p.Outside :=
  (rpow_le_rpow_of_exponent_ge p.pos p.a1 (by norm_num : (47/100:ℝ) ≤ 1/2)).trans t

end Scale

end Ricci5.Kummer.Residual
