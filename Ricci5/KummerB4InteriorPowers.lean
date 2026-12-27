import Ricci5.KummerB4PowerSigns

/-! # Inner gains with margins for equivalent radii -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

def Tube := p.s ≤ p.a^(41/100:ℝ)
def Cap := p.s ≤ p.a^(9/10:ℝ)
def Outside := p.a^(1/2:ℝ) ≤ p.s
def Outer := p.a^(47/100:ℝ) ≤ p.s

theorem axial_gain : p.axis ≤ 2 * p.innerBudget := by
  have x : p.l^2*p.m ≤ p.innerBudget := by shell_power p
  have y : p.s*p.shift ≤ p.innerBudget := by shell_power p
  rw [axis,two_mul]
  exact add_le_add x ((mul_le_mul_of_nonneg_right p.gauge_le p.shift_pos.le).trans y)

theorem time_ratio (t : p.Tube) : p.l ≤ p.gain := by
  have h := p.log_upper t; shell_power p

theorem tube_ratio (t : p.Tube) : p.l ≤ 1 := (p.time_ratio t).trans p.gain_le

theorem s_le_l : p.s ≤ p.l := by shell_power p

theorem transfer_gain (t : p.Tube) : p.reg*p.D ≤ 3 * p.innerBudget := by
  have z : p.D ≤ 3*p.m := by
    have q : p.shift ≤ p.m := mul_le_of_le_one_left p.m_pos.le (p.tube_ratio t)
    rw [D]; linarith [p.dh_le]
  have e : p.s^2*p.m ≤ p.innerBudget := by shell_power p
  have s : p.reg ≤ p.s^2 := mul_le_of_le_one_left (sq_nonneg _) p.small
  exact (mul_le_mul s z p.D_pos.le (sq_nonneg _)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left e (by norm_num))

theorem cap_gain (t : p.Cap) : p.reg ≤ p.innerBudget := by
  have h := p.log_upper t
  apply le_trans (b:=p.s^2)
  · exact mul_le_of_le_one_left (sq_nonneg _) p.small
  shell_power p

theorem splice_gain (t : p.Outside) : p.D ≤ 3*p.innerBudget := by
  have h := p.log_lower t
  have x : p.cone ≤ p.innerBudget := by shell_power p
  have y : p.ale ≤ p.innerBudget := by shell_power p
  have z : p.shift ≤ p.innerBudget := by shell_power p
  rw [D,dh]; linarith

theorem leaf_gain (t : p.Outside) : p.dh ≤ 2*p.gain := by
  have h := p.log_lower t
  have x : p.m ≤ p.gain := by shell_power p
  exact p.dh_le.trans (by gcongr)

end Scale

end Ricci5.Kummer.Residual
