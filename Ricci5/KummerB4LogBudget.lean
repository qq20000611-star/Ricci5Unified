import Ricci5.KummerB4TestWeights

/-! # Absorbing the dyadic shell count in the spare tenth power -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

def count := 1 + |log p.a|
def dyadic (n : ℕ) := p.a*2^n
def tally := 1+1/log 2

theorem count_pos : 0 < p.count := by unfold count; positivity
theorem tally_pos : 0 < tally := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold tally
  positivity

theorem shell_count {n : ℕ} (r : p.dyadic n ≤ 1) :
    (↑(n+1) : ℝ) ≤ tally*p.count := by
  have b : 0 < log 2 := log_pos (by norm_num)
  have h := log_nonpos (mul_pos p.pos (pow_pos (by norm_num : (0:ℝ) < 2) n)).le r
  rw [log_mul p.pos.ne' (by positivity),log_pow] at h
  rw [tally,count,abs_of_nonpos p.loga]
  push_cast
  field_simp
  nlinarith [p.loga]

theorem log_price : p.count ≤ 10*p.a^(-(1/10):ℝ) := by
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos p.pos (-(1/10)))
  rw [log_rpow p.pos] at h
  rw [count,abs_of_nonpos p.loga]
  linarith

theorem slack_price : p.a^2*p.slack*p.count ≤ 10*(p.a^(5/2:ℝ)/p.L^4) := by
  apply (mul_le_mul_of_nonneg_left p.log_price
    (mul_nonneg (sq_nonneg _) p.slack_pos.le)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by shell_power p) (by norm_num)

theorem sum_price : p.a^2*p.pairBudget*p.count ≤ 10*p.pricePair := by
  have l := p.slack_price
  have h := mul_nonneg (mul_nonneg p.nn (sq_nonneg p.a)) p.count_pos.le
  change _ ≤ 10 * (p.ε * p.a^2 * p.count + _)
  rw [pairBudget]
  linarith

end Scale

end Ricci5.Kummer.Residual
