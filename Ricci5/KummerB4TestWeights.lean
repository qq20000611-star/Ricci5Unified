import Ricci5.KummerB4CorrectionPowers

/-! # Time and mixed contributions to the paired density -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

def mode := p.a^2/p.s^4
def linearSize := p.omega / p.s
def timeSize := p.mode / p.L^2
def axialSize := p.mode / p.L
def bill := p.mode * p.pairBudget
def loss (α : ℝ) := (p.L / p.a)^α
def pricePair := p.ε*p.a^2*(1+|log p.a|)+p.a^(5/2:ℝ)/p.L^4
def target (α : ℝ) := p.loss α * p.pricePair

theorem mode_pos : 0 < p.mode := div_pos (sq_pos_of_pos p.pos) (pow_pos p.s0 4)
theorem bill_pos : 0 < p.bill := mul_pos p.mode_pos p.pair_pos

theorem test_time : p.timeSize * p.omega ≤ p.bill := by
  have s := p.s0
  have l := p.length
  have u := (p.pair_time.trans p.pair_extra)
  rw [timeSize,bill,div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ p.mode_pos.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p.s0)
  convert u using 1
  rw [Scale.l]
  field_simp

theorem test_mixed : p.axialSize * p.linearSize ≤ p.bill := by
  have s := p.s0
  have l := p.length
  have u := (p.pair_l.trans p.pair_extra)
  rw [axialSize,linearSize,bill,div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ p.mode_pos.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p.s0)
  convert u using 1
  rw [Scale.l]
  field_simp

theorem length_lower : p.a ≤ p.L := by
  exact (log_le_log_iff p.pos p.length).mp (by linarith [p.loga,p.logSlow])

theorem loss_one {α : ℝ} (e : 0 ≤ α) : 1 ≤ p.loss α :=
  one_le_rpow ((one_le_div p.pos).mpr p.length_lower) e
theorem loss_pos (α : ℝ) : 0 < p.loss α :=
  rpow_pos_of_pos (div_pos p.length p.pos) _

theorem pricePair_nonneg : 0 ≤ p.pricePair := by
  unfold pricePair
  have := p.nn
  have := p.length
  have := p.pos
  positivity

end Scale

end Ricci5.Kummer.Residual
