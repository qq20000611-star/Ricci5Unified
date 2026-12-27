import Ricci5.KummerA5Rates

/-! # Absolute dyadic sums and both sides of the cutoff -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {B b r A x : ℝ} {m n : ℕ} {f : ℕ → ℝ}

theorem geo_tail (d : 0 < B) (a : 0 < x) : ∑' i, (scale B i)^x ≤ geom x * B^x :=
  (geo_summable d a).tsum_le_of_sum_range_le (geo_sum d a)

theorem geo_paid (d : 0 < B) (a : 0 < x) (t : 0 ≤ A)
    (e : ∀ i, |f i| ≤ A * (scale B i)^x) :
    Summable f ∧ |∑' i, f i| ≤ A * (geom x * B^x) := by
  have j := (geo_summable d a).mul_left A
  have u := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) e j
  refine ⟨u.of_abs,?_⟩
  apply le_trans _ (u.tsum_le_tsum e j |>.trans ?_)
  · simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm u.of_abs.norm
  rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (geo_tail d a) t

theorem scale_add (B : ℝ) (n i : ℕ) : scale B (n+i) = scale (scale B n) i := by
  rw [scale,scale,scale,pow_add,mul_assoc]

theorem scale_lt (d : 0 < B) (l : m < n) : scale B n < scale B m := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from l)
  rw [e,scale_add]
  exact (scale_le (scale_pos d (m+1)) _).trans_lt (by rw [scale_succ]; linarith [scale_pos d m])

theorem choose_level (d : 0 < r) (a : r ≤ B) : ∃ n, r ≤ scale B n ∧ scale B n < 2*r := by
  have h : ∃ k, scale B k < r := ((scale_lim B).eventually (gt_mem_nhds d)).exists
  have e := Nat.find_spec h
  have u : 0 < Nat.find h := Nat.pos_of_ne_zero (by
    intro b; rw [b,scale_zero] at e; linarith)
  refine ⟨Nat.find h-1,le_of_not_gt (Nat.find_min h (Nat.sub_lt u (by decide))),?_⟩
  have j := scale_succ B (Nat.find h-1)
  rw [Nat.sub_add_cancel u] at j; linarith

theorem coarse_paid (d : 0 < B) (a : x < 0) (t : 0 ≤ A) (n : ℕ)
    (e : ∀ i < n, |f i| ≤ A * (scale B i)^x) :
    |∑ i ∈ Finset.range n, f i| ≤ A * (geom (-x) * (scale B n)^x) := by
  have s := coarse_sum d (neg_pos.mpr a) (scale_pos d n) n
  rw [neg_neg] at s
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left s t)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i l
  have b := Finset.mem_range.mp l
  rw [coarse,ite_eq_right (not_le.mpr (scale_lt d b)),neg_neg]
  exact e i b

end Ricci5.Kummer.Terminal
