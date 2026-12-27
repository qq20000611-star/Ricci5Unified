import Ricci5.KummerB4Scales

/-! # Power comparisons from the five logarithmic inequalities -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

macro "shell_power " p:term : tactic => `(tactic|
  (have ha := Scale.pos $p
   have hs := Scale.s0 $p
   have hL := Scale.length $p
   simp only [Scale.innerBudget,Scale.source,Scale.gain,Scale.omega,Scale.shift,
     Scale.cone,Scale.ale,Scale.l,Scale.m,Scale.slack]
   apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
   simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_rpow,
     Real.log_pow,Real.log_one]
   try norm_num
   all_goals linarith [Scale.logs $p,Scale.loga $p,Scale.logL $p,Scale.ars $p,Scale.logSlow $p]))

theorem decay : p.m ≤ 1 := by shell_power p
theorem conical : p.cone ≤ p.m := by shell_power p
theorem fast : p.ale ≤ p.m := by shell_power p
theorem shift_bound : p.shift ≤ p.a / p.L := by shell_power p
theorem shift_gain : p.shift ≤ p.gain := by shell_power p
theorem size : p.omega ≤ p.gain := by shell_power p
theorem omega_le : p.omega ≤ 1 := p.size.trans p.slow
theorem gain_le : p.gain ≤ 1 := p.slow

theorem log_lower {a : ℝ} (h : p.a^a ≤ p.s) : a*log p.a ≤ log p.s := by
  have e := log_le_log (rpow_pos_of_pos p.pos a) h
  rwa [log_rpow p.pos] at e

theorem log_upper {a : ℝ} (h : p.s ≤ p.a^a) : log p.s ≤ a*log p.a := by
  have e := log_le_log p.s0 h
  rwa [log_rpow p.pos] at e

end Scale

end Ricci5.Kummer.Residual
