import Ricci5.KummerA2Steps

/-! # Scale-independent upper bounds on the small side of a dyadic split -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def geom (p : ℝ) : ℝ := 2^p / (2^p - (1:ℝ))
def fine (p h b : ℝ) : ℝ := if b ≤ h then b^p else 0
def coarse (p h b : ℝ) : ℝ := if b ≤ h then 0 else b^(-p)

variable {B p h b : ℝ}

theorem geom_pos (a : 0 < p) : 0 < geom p := by
  have t := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) a
  exact div_pos (by positivity) (sub_pos.mpr t)

theorem debt (a : 0 < p) (d : 0 < b) :
    b^p + geom p * (b/2)^p = geom p * b^p := by
  have t := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) a
  have := sub_pos.mpr t
  rw [Real.div_rpow d.le (by norm_num)]
  unfold geom
  field_simp
  ring

theorem fine_step (a : 0 < p) (d : 0 < b) (r : 0 < h) :
    fine p h b + geom p * (min (b/2) h)^p ≤ geom p * (min b h)^p := by
  unfold fine
  split
  · rename_i e
    rw [min_eq_left e,min_eq_left (show b/2 ≤ h by linarith),debt a d]
  rw [zero_add]
  apply mul_le_mul_of_nonneg_left _ (geom_pos a).le
  exact Real.rpow_le_rpow (by positivity) (min_le_min_right h (by linarith)) a.le

theorem fine_sum (d : 0 < B) (a : 0 < p) (r : 0 < h) (n : ℕ) :
    ∑ j ∈ Finset.range n, fine p h (scale B j) ≤ geom p * h^p := by
  have s (k : ℕ) :
      (∑ j ∈ Finset.range k, fine p h (scale B j)) + geom p * (min (scale B k) h)^p
      ≤ geom p * h^p := by
    induction k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,scale_zero,zero_add]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (min_le_right _ _) a.le) (geom_pos a).le
    | succ k ih =>
      rw [Finset.sum_range_succ,scale_succ,add_assoc]
      exact (add_le_add_right (fine_step a (scale_pos d k) r) _).trans ih
  exact (le_add_of_nonneg_right (mul_nonneg (geom_pos a).le
    (Real.rpow_nonneg (le_min (scale_pos d n).le r.le) _))).trans (s n)

theorem fine_nn (p h : ℝ) (d : 0 < b) : 0 ≤ fine p h b := by
  unfold fine; split <;> positivity

end Ricci5.Kummer.AxisHeat
