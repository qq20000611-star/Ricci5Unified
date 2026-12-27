import Ricci5.KummerB4CorrectionPowers

/-! # Gaps between nominal support radii and comparison with the analytic budget -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real
namespace Scale
variable (p : Scale)

theorem price : p.a^(1/100:ℝ) ≤ p.gain := by shell_power p

theorem upper {A x y : ℝ} (h : p.s ≤ A*p.a^x)
    (u : A * p.gain ≤ 1) (q : y+1/100 ≤ x) : p.s ≤ p.a^y := by
  have na : 0 < A := pos_of_mul_pos_left (p.s0.trans_le h) (rpow_pos_of_pos p.pos x).le
  have g := (mul_le_mul_of_nonneg_left p.price na.le).trans u
  calc p.s ≤ A*p.a^x := h
       _ ≤ A*p.a^(y+1/100) := mul_le_mul_of_nonneg_left
         (rpow_le_rpow_of_exponent_ge p.pos p.a1 q) na.le
       _ ≤ p.a^y := by
         rw [rpow_add p.pos,mul_comm (p.a^y),←mul_assoc]
         exact mul_le_of_le_one_left (rpow_pos_of_pos p.pos _).le g

theorem lower {A x y : ℝ} (h : p.a^x ≤ A*p.s)
    (u : A * p.gain ≤ 1) (q : x+1/100 ≤ y) : p.a^y ≤ p.s := by
  have na : 0 < A := pos_of_mul_pos_left ((rpow_pos_of_pos p.pos x).trans_le h) p.s0.le
  have g := (mul_le_mul_of_nonneg_left p.price na.le).trans u
  calc p.a^y ≤ p.a^(x+1/100) := rpow_le_rpow_of_exponent_ge p.pos p.a1 q
       _ ≤ p.s := by
         rw [rpow_add p.pos]
         exact (mul_le_mul_of_nonneg_right h (rpow_pos_of_pos p.pos _).le).trans (by
           rw [mul_right_comm]; exact mul_le_of_le_one_left p.s0.le g)

theorem tube_of_radius {A : ℝ} (h : p.s ≤ A*p.a^(42/100:ℝ)) (u : A * p.gain ≤ 1) :
    p.Tube := p.upper h u (by norm_num)

theorem cap_of_radius {A : ℝ} (h : p.s ≤ A*p.a) (u : A * p.gain ≤ 1) :
    p.Cap := p.upper (x:=1) (by simpa using h) u (by norm_num)

theorem taper_of_radius {A : ℝ} (h : p.a^(49/100:ℝ) ≤ A*p.s) (u : A * p.gain ≤ 1) :
    p.Outside := p.lower h u (by norm_num)

theorem shell_of_radius {A : ℝ} (h : p.a^(46/100:ℝ) ≤ A*p.s) (u : A * p.gain ≤ 1) :
    p.Outer := p.lower h u (by norm_num)

end Scale

end Ricci5.Kummer.Residual
