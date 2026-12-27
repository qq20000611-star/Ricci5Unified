import Ricci5.KummerB4PairPowers

/-! # Common weight for the operator comparison and the quadratic remainder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

def Leaf (C : ℝ) := C = 0 ∨ (p.Outside ∧ C ≤ p.dh)
def correction (C : ℝ) := (p.reg+p.omega)*p.omega+p.omega*(p.l+C+(p.gauge+p.reg))

theorem leaf_size {C : ℝ} (h : p.Leaf C) : C ≤ 2*p.gain := by
  rcases h with rfl|⟨g,c⟩
  · exact mul_nonneg (by norm_num) p.gain_pos.le
  · exact c.trans (p.leaf_gain g)

theorem leaf_pair {C : ℝ} (h : p.Leaf C) : C*p.omega ≤ 2*(p.s^2*p.slack) := by
  rcases h with rfl|⟨g,c⟩
  · rw [zero_mul]; have := p.slack_pos; positivity
  · exact (mul_le_mul_of_nonneg_right
      (c.trans (p.dh_le.trans (by linarith [p.decay]))) p.omega_pos.le).trans
      (mul_le_mul_of_nonneg_left (p.pair_shell g) (by norm_num))

theorem gauge_ratio : p.gauge ≤ p.l := p.gauge_le.trans p.s_le_l

theorem correction_gain {C : ℝ} (h : p.Leaf C) (t : p.Tube) :
    p.correction C ≤ 7*p.innerBudget := by
  have s := p.time_ratio t
  have e := p.gauge_ratio.trans s
  have r := p.reg_le_gauge.trans e
  have c := p.leaf_size h
  rw [correction,innerBudget]
  have h₁ := mul_le_mul_of_nonneg_right
    (show p.reg+p.omega ≤ 2*p.gain from by linarith [p.size]) p.omega_pos.le
  have h₂ := mul_le_mul_of_nonneg_left
    (show p.l+C+(p.gauge+p.reg) ≤ 5*p.gain from by linarith) p.omega_pos.le
  linarith

theorem correction_pair {C : ℝ} (h : p.Leaf C) :
    p.correction C ≤ 7*(p.s^2*p.slack) := by
  have e := (mul_le_mul_of_nonneg_right p.gauge_ratio p.omega_pos.le).trans p.pair_l
  have r := (mul_le_mul_of_nonneg_right p.reg_le_gauge p.omega_pos.le).trans e
  rw [correction]
  linarith [p.pair_l,p.pair_sq,p.leaf_pair h]

theorem green_cost :
    p.l^2*p.omega+p.l*p.omega+p.l^2*p.omega ≤ 3*(p.s^2*p.slack) := by
  linarith [p.pair_l,p.pair_time]

theorem pair_reg : p.reg ≤ p.s^2 * p.pairBudget := by
  rw [reg,pairBudget,mul_comm p.ε]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p.slack_pos.le) (sq_nonneg _)

theorem pair_extra : p.s^2*p.slack ≤ p.s^2 * p.pairBudget :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p.nn) (sq_nonneg _)

theorem pair_reg_diff : p.reg+p.reg*p.D ≤ 4*(p.s^2*p.pairBudget) := by
  linarith [p.pair_reg, mul_le_mul_of_nonneg_left p.D_le p.reg_nn]

theorem small_reg_diff (t : p.Cap) : p.reg+p.reg*p.D ≤ 4*p.innerBudget := by
  linarith [p.cap_gain t,mul_le_mul_of_nonneg_left p.D_le p.reg_nn]

end Scale

end Ricci5.Kummer.Residual
