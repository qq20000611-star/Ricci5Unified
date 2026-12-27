import Ricci5.KummerB4Gains

/-! # Positive scales and uniform envelopes -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

macro "shell_sign " p:term : tactic => `(tactic|
  (have ha := Scale.pos $p
   have hs := Scale.s0 $p
   have hL := Scale.length $p
   have he := Scale.nn $p
   simp only [Scale.innerBudget,Scale.source,Scale.gain,Scale.omega,Scale.axis,
     Scale.pairBudget,Scale.gauge,Scale.reg,Scale.D,Scale.shift,Scale.dh,Scale.cone,
     Scale.ale,Scale.l,Scale.m,Scale.slack,Scale.tail]
   positivity))

theorem m_pos : 0 < p.m := by shell_sign p
theorem l_pos : 0 < p.l := by shell_sign p
theorem shift_pos : 0 < p.shift := by shell_sign p
theorem dh_pos : 0 < p.dh := by shell_sign p
theorem D_pos : 0 < p.D := by shell_sign p
theorem gain_pos : 0 < p.gain := by shell_sign p
theorem omega_pos : 0 < p.omega := by shell_sign p
theorem source_pos : 0 < p.source := by shell_sign p
theorem gauge_nn : 0 ≤ p.gauge := by shell_sign p
theorem reg_nn : 0 ≤ p.reg := by shell_sign p
theorem slack_pos : 0 < p.slack := by shell_sign p
theorem inner_pos : 0 < p.innerBudget := by shell_sign p
theorem axis_nn : 0 ≤ p.axis := by shell_sign p
theorem pair_pos : 0 < p.pairBudget := by shell_sign p
theorem tail_pos (α β : ℝ) : 0 < p.tail α β := by shell_sign p

theorem dh_le : p.dh ≤ 2*p.m := by
  rw [dh,two_mul]; exact add_le_add p.conical p.fast
theorem D_le : p.D ≤ 3 := by
  rw [D]; linarith [p.dh_le,p.decay,p.shift_gain,p.gain_le]

theorem reg_le_gauge : p.reg ≤ p.gauge :=
  mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_left p.s0.le p.unit) p.nn

theorem gauge_le : p.gauge ≤ p.s := mul_le_of_le_one_left p.s0.le p.small
theorem reg_le : p.reg ≤ 1 := p.reg_le_gauge.trans (p.gauge_le.trans p.unit)

end Scale

end Ricci5.Kummer.Residual
