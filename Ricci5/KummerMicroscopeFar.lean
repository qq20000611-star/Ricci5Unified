import Ricci5.KummerMicroscopeSlow

/-! # Uniform control of periods on scales larger than the marked collar -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

namespace Focus
variable (a b : Focus i)

theorem component (j : Fin 3) : |a.spin j| ≤ a.mass^2 := by
  have k := PeriodFrame.magnitude_sq a.spin
  rw [PeriodFrame.horizontal_sq,←a.square] at k
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs]
  fin_cases j <;> norm_num <;>
    linarith [sq_nonneg (a.spin 0),sq_nonneg (a.spin 1),sq_nonneg (a.spin 2)]

theorem stretch (c : Close a.pin b.pin h) : b.extent ≤ a.extent + h := by
  rcases le_total h 1 with u|u
  · have v : |b.extent-a.extent| ≤ L.r*(5*h) := scale_diff _ _ L.ap.pos c u
    nlinarith [le_abs_self (b.extent-a.extent),c.nn,mul_le_mul_of_nonneg_right L.ap.tiny c.nn]
  linarith [a.long,b.short]

theorem decrease (e : 0 < r) (m : a.mass ≤ r) (d : a.mass ≤ a.extent) :
    a.mass^2*(r/a.extent)^L.p.α ≤ r^2 := by
  rcases le_total r a.extent with u|u
  · have j := Real.rpow_le_one (div_nonneg e.le a.long.le) ((div_le_one a.long).mpr u)
      L.p.holder.pos.le
    exact (mul_le_of_le_one_right (sq_nonneg _) j).trans (pow_le_pow_left₀ a.positive.le m 2)
  have v := Real.rpow_le_rpow_of_exponent_le ((one_le_div a.long).mpr u)
    (show L.p.α ≤ (2:ℝ) by linarith [L.p.holder.lt])
  rw [Real.rpow_two] at v
  exact (mul_le_mul (pow_le_pow_left₀ a.positive.le d 2) v
    (Real.rpow_nonneg (div_nonneg e.le a.long.le) _) (sq_nonneg _)).trans_eq
      (by have := a.long; field_simp)

theorem far_past (e : b.pin.1 ≤ a.pin.1) (w : 0 < h) (v : 0 < r)
    (d : a.mass ≤ a.extent) (f : b.mass ≤ b.extent)
    (m : a.mass ≤ r) (l : b.mass ≤ r)
    (k : distP a.pin b.pin ≤ r*h) (j : Fin 3) :
    |b.spin j-a.spin j| ≤ 32*r^2*h^L.p.α := by
  have y := (abs_sub _ _).trans (add_le_add (b.component j) (a.component j))
  rcases le_total (r*h) a.extent with s|s
  · refine (a.variation_past b e ((close_dist _ _).inc (k.trans s)) (mul_pos v w) k j).trans ?_
    rw [mul_div_right_comm,Real.mul_rpow (div_nonneg v.le a.long.le) w.le,
      ←mul_assoc,mul_assoc 32]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.decrease v m d)
      (by norm_num)) (Real.rpow_nonneg w.le _)
  refine y.trans ?_
  rcases le_total h 1 with t|t
  · have q := b.positive
    have q' := a.positive
    have l := a.stretch b ((close_dist _ _).inc k)
    have n := Real.rpow_le_rpow_of_exponent_ge w t (show L.p.α ≤ (2:ℝ) by linarith [L.p.holder.lt])
    rw [Real.rpow_two] at n
    have i := pow_le_pow_left₀ q.le (show b.mass ≤ 2*(r*h) by linarith) 2
    have o := pow_le_pow_left₀ q'.le (d.trans s) 2
    nlinarith [mul_le_mul_of_nonneg_left n (sq_nonneg r),sq_nonneg (r*h)]
  have o := Real.one_le_rpow t L.p.holder.pos.le
  nlinarith [pow_le_pow_left₀ b.positive.le l 2,pow_le_pow_left₀ a.positive.le m 2,
    mul_le_mul_of_nonneg_left o (sq_nonneg r)]

end Focus

end Ricci5.Microscope
