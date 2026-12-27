import Ricci5.KummerA2Coarse
import Ricci5.KummerA2Telescoping
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Absolute summation and estimates for a family and its finite differences -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {B p k C h : ℝ} {u : Family} {w : Word} {z y : Y}

theorem geo_sum (d : 0 < B) (a : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range n, (scale B j)^p ≤ geom p * B^p := by
  simpa only [fine,ite_eq_left (scale_le d _)] using fine_sum d a d n

theorem geo_summable (d : 0 < B) (a : 0 < p) :
    Summable (fun j => (scale B j)^p) :=
  summable_of_sum_range_le (fun n => Real.rpow_nonneg (scale_pos d n).le _) (geo_sum d a)

theorem cost_sum {f g : ℝ → ℝ} {A : ℝ} (d : 0 < B) (c : 0 ≤ C)
    (e : ∀ b, 0 < b → |f b| ≤ C * g b)
    (s : ∀ n, ∑ j ∈ Finset.range n, g (scale B j) ≤ A) (n : ℕ) :
    ∑ j ∈ Finset.range n, |f (scale B j)| ≤ C * A := by
  refine (Finset.sum_le_sum (fun j _ => e _ (scale_pos d j))).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (s _) c

theorem abs_series {f : ℕ → ℝ} (s : ∀ n, ∑ j ∈ Finset.range n, |f j| ≤ C) :
    |∑' j, f j| ≤ C := by
  have t := summable_of_sum_range_le (fun n => abs_nonneg (f n)) s
  apply le_trans _ (t.tsum_le_of_sum_range_le s)
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm t.of_abs.norm

def Rate (u : Family) (w : Word) (p C : ℝ) :=
  ∀ b, 0 < b → ∀ z, |u b w z| ≤ C * b^p

theorem Rate.sum (e : Rate u w p C) (d : 0 < B) (a : 0 < p) (z : Y) :
    Summable (fun n => u (scale B n) w z) := by
  apply Summable.of_norm_bounded ((geo_summable d a).mul_left C)
  intro n
  rw [Real.norm_eq_abs]
  exact e _ (scale_pos d n) z

theorem Rate.bound (e : Rate u w p C) (d : 0 < B) (a : 0 < p) (c : 0 ≤ C) (z : Y) :
    |total B u w z| ≤ C * (geom p * B^p) :=
  abs_series (cost_sum (f:=fun b => u b w z) d c (fun b j => e b j z) (geo_sum d a))

theorem fine_total (d : 0 < B) (a : 0 < p) (c : 0 ≤ C) (r : 0 < h)
    (e : ∀ b, 0 < b → |u b w z| ≤ C * b^p)
    (off : ∀ b, h < b → u b w z = 0) :
    |total B u w z| ≤ C * (geom p * h^p) := by
  apply abs_series
  apply cost_sum (f:=fun b => u b w z) d c _ (fine_sum d a r)
  intro b g
  unfold fine
  split
  · exact e b g
  · rename_i i
    rw [off b (lt_of_not_ge i),abs_zero,mul_zero]

end Ricci5.Kummer.AxisHeat
