import Ricci5.KummerB4HeatGrid
import Ricci5.KummerB4Mesh

/-! # Comparing dyadic and physical radii in the tail seminorm -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
variable {K s R h p α : ℝ}

/-- Bounded ratios only in the direction s ≤ K R are needed.
    This allows arbitrarily small active boxes near other axes. -/
def price (K p : ℝ) := K * K^p

theorem price_one (u : 1 ≤ K) (v : 0 ≤ p) : 1 ≤ price K p :=
  one_le_mul_of_one_le_of_one_le u (Real.one_le_rpow u v)

theorem shell_le (u : 1 ≤ K) (v : 0 ≤ p) (t : 0 < s) (r : 0 < R)
    (b : s ≤ K * R) : s^p ≤ price K p * R^p := by
  have k := zero_le_one.trans u
  refine (Real.rpow_le_rpow t.le b v).trans ?_
  rw [Real.mul_rpow k r.le,price,mul_assoc]
  exact le_mul_of_one_le_left (by positivity) u

theorem increment_le (u : 1 ≤ K) (v : 0 ≤ α) (q : α ≤ p)
    (t : 0 < s) (r : 0 < R) (w : 0 < h) (b : s ≤ K * R) :
    s^p * (K * (h/s)^α) ≤ price K p * R^p * (h/R)^α := by
  have k := zero_le_one.trans u
  have e := Real.rpow_le_rpow t.le b (sub_nonneg.mpr q)
  rw [Real.mul_rpow k r.le] at e
  have l := e.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le u (sub_le_self p v)) (by positivity))
  rw [Real.rpow_sub t,Real.rpow_sub r] at l
  rw [Real.div_rpow w.le t.le,Real.div_rpow w.le r.le,price]
  calc
    _ = K * h^α * (s^p / s^α) := by ring
    _ ≤ K * h^α * (K^p * (R^p / R^α)) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by ring

theorem distant_le (u : 1 ≤ K) (v : 0 ≤ α) (a : α ≤ 1) (q : α ≤ p)
    (t : 0 < s) (r : 0 < R) (w : 0 < h) (b : s ≤ K * R)
    (l : s ≤ K * h) : s^p ≤ price K p * R^p * (h/R)^α := by
  have k := zero_le_one.trans u
  have m : 1 ≤ K * (h/s)^α := by
    have g := Real.one_le_rpow (show 1 ≤ K * (h/s) by
      rw [← mul_div_assoc,le_div_iff₀ t,one_mul]
      exact l) v
    rw [Real.mul_rpow k (by positivity)] at g
    exact g.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le u a).trans_eq (Real.rpow_one _)) (by positivity))
  exact (le_mul_of_one_le_right (Real.rpow_nonneg t.le p) m).trans
    (increment_le u v q t r w b)

end FlatCylinder

end Ricci5.Kummer.Residual
