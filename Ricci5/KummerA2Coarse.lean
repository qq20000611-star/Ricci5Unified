import Ricci5.KummerA2Geometric

/-! # Scale-independent upper bounds on large scales and the noninteger synthesis estimate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {B p h b k : ℝ}

theorem coarse_debt (a : 0 < p) (d : 0 < b) :
    geom p * (2*b)^(-p) + b^(-p) = geom p * b^(-p) := by
  have t := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) a
  have := sub_pos.mpr t
  rw [Real.mul_rpow (by norm_num) d.le,Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num)]
  unfold geom
  field_simp
  ring

theorem coarse_step (a : 0 < p) (d : 0 < b) (r : 0 < h) :
    geom p * (max (2*b) h)^(-p) + coarse p h b ≤ geom p * (max b h)^(-p) := by
  unfold coarse
  split
  · rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ (geom_pos a).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (max_le_max (show b ≤ 2*b by linarith) le_rfl)
      (neg_nonpos.mpr a.le)
  rename_i e
  rw [max_eq_left (show h ≤ 2*b by linarith),max_eq_left (le_of_not_ge e),coarse_debt a d]

theorem coarse_sum (d : 0 < B) (a : 0 < p) (r : 0 < h) (n : ℕ) :
    ∑ j ∈ Finset.range n, coarse p h (scale B j) ≤ geom p * h^(-p) := by
  have s (m : ℕ) :
      (∑ j ∈ Finset.range m, coarse p h (scale B j)) ≤
        geom p * (max (2*scale B m) h)^(-p) := by
    induction m with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,scale_zero]
      have := geom_pos a; positivity
    | succ m ih =>
      rw [Finset.sum_range_succ,scale_succ,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact (add_le_add_left ih _).trans (coarse_step a (scale_pos d m) r)
  exact (s n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos r (le_max_right _ _) (neg_nonpos.mpr a.le)) (geom_pos a).le)

def modulus (p k : ℝ) := geom p + geom (k-p)
def crossing (p k h b : ℝ) := fine p h b + h^k * coarse (k-p) h b

theorem modulus_pos (a : 0 < p) (j : p < k) : 0 < modulus p k :=
  add_pos (geom_pos a) (geom_pos (sub_pos.mpr j))

theorem crossing_sum (d : 0 < B) (a : 0 < p) (j : p < k) (r : 0 < h) (n : ℕ) :
    ∑ i ∈ Finset.range n, crossing p k h (scale B i) ≤ modulus p k * h^p := by
  unfold crossing
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  refine (add_le_add (fine_sum d a r _)
    (mul_le_mul_of_nonneg_left (coarse_sum d (sub_pos.mpr j) r n) (by positivity))).trans ?_
  rw [mul_left_comm (h^k),←Real.rpow_add r,show k + -(k-p) = p by ring,
    ←add_mul,modulus]

end Ricci5.Kummer.AxisHeat
