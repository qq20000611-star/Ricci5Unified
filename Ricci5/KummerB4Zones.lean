import Ricci5.KummerB4Radii

/-! # Separate geometry, embedding and residual cutoffs -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real

structure Zone where
  A : ℝ
  C : ℝ
  r : ℝ
  χ : ℝ
  ι : ℝ
  pos : 0 < A
  one : A ≤ 1
  c : 1 ≤ C
  small : 4*C*A^(1/100:ℝ) ≤ 1
  full : r ≤ A^(43/100:ℝ)/2 → χ = 1
  vanish : A^(43/100:ℝ) ≤ r → χ = 0
  inside : r ≤ A^(46/100:ℝ) → ι = 1
  outside : A^(445/1000:ℝ) ≤ r → ι = 0

namespace Zone
variable (p : Zone)
def Inner := p.r ≤ p.A^(445/1000:ℝ)
def Shell := p.A^(46/100:ℝ) ≤ p.r ∧ p.r ≤ p.A^(43/100:ℝ)
def Core := p.r ≤ p.C*p.A
def Far := p.A^(43/100:ℝ) ≤ p.r

theorem order {x y : ℝ} (h : x ≤ y) : p.A^y ≤ p.A^x :=
  rpow_le_rpow_of_exponent_ge p.pos p.one h

theorem margin {x y : ℝ} (h : x+1/100 ≤ y) : 4*p.C*p.A^y ≤ p.A^x := by
  apply (mul_le_mul_of_nonneg_left (p.order h) (by linarith [p.c] : 0 ≤ 4*p.C)).trans
  rw [rpow_add p.pos,mul_comm (p.A^x),←mul_assoc]
  exact mul_le_of_le_one_left (rpow_pos_of_pos p.pos _).le p.small

theorem inner_full (t : p.Inner) : p.χ = 1 := by
  apply p.full
  have e := p.margin (by norm_num : (43/100:ℝ)+1/100 ≤ 445/1000)
  have h := mul_le_mul_of_nonneg_right p.c (rpow_pos_of_pos p.pos (445/1000:ℝ)).le
  unfold Inner at t
  linarith [(rpow_pos_of_pos p.pos (445/1000:ℝ)).le]

theorem core_uncut (t : p.r ≤ 2*p.C*p.A) : p.r ≤ p.A^(49/100:ℝ) := by
  have h := p.margin (by norm_num : (49/100:ℝ)+1/100 ≤ 1)
  rw [rpow_one] at h
  linarith [mul_pos (zero_lt_one.trans_le p.c) p.pos]

theorem core_inner (t : p.Core) : p.Inner :=
  (p.core_uncut (by unfold Core at t; linarith [mul_pos (zero_lt_one.trans_le p.c) p.pos])).trans
    (p.order (by norm_num))

theorem full_core (t : p.Core) : p.χ = 1 := p.inner_full (p.core_inner t)

theorem collar : p.A^(43/100:ℝ) < p.A^(42/100:ℝ) := by
  have h := p.margin (by norm_num : (42/100:ℝ)+1/100 ≤ 43/100)
  linarith [mul_le_mul_of_nonneg_right p.c (rpow_pos_of_pos p.pos (43/100:ℝ)).le,
    rpow_pos_of_pos p.pos (43/100:ℝ)]

theorem support : p.ι ≠ 0 → p.Inner :=
  fun h => le_of_not_gt (fun e => h (p.outside e.le))

theorem complement : 1-p.ι ≠ 0 → p.A^(46/100:ℝ) ≤ p.r :=
  fun h => le_of_not_gt (fun e => h (by rw [p.inside e.le,sub_self]))

theorem partition : p.χ*p.ι + (1-p.ι) = 1 := by
  by_cases g : p.ι = 0
  · simp [g]
  simp [p.inner_full (p.support g)]
end Zone

end Ricci5.Kummer.Residual
