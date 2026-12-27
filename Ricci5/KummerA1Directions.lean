import Ricci5.KummerA1Cylinder

/-! # The differential in space-time coordinates and a mean value bound along a segment -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

theorem resolve (x : E) :
    ((0:ℝ),x) = ∑ i, (x i) • dir (some i) := by
  apply Prod.ext
  · simp [Prod.fst_sum,dir]
  · simpa only [Prod.snd_sum,Prod.snd_smul,dir] using!
      (move_full x).symm

theorem spatial_diff (F : Scalar) (z : Y) (x : E) :
    fderiv ℝ F z (0,x) = ∑ i, x i * X i F z := by
  rw [resolve,map_sum]
  simp only [map_smul,smul_eq_mul,X,pd]

theorem total_diff (F : Scalar) (z : Y) (v : Y) :
    fderiv ℝ F z v = v.1 * Dt F z + ∑ i, v.2 i * X i F z := by
  have u : v = v.1 • dir none + (0,v.2) := by
    cases v; simp [dir,Prod.mk_add_mk]
  conv_lhs => arg 2; rw [u]
  rw [map_add,map_smul,smul_eq_mul,spatial_diff]; rfl

theorem spatial_bound {F : Scalar} {z : Y} {C : ℝ}
    (b : ∀ i, |X i F z| ≤ C) (x : E) :
    |fderiv ℝ F z (0,x)| ≤ 5*C*‖x‖ := by
  rw [spatial_diff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (i : Ix) : |x i * X i F z| ≤ ‖x‖*C := by
    rw [abs_mul]; exact mul_le_mul (coord_le x i) (b i) (abs_nonneg _) (norm_nonneg _)
  apply (Finset.sum_le_sum (fun i _ => h i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

variable {F : Scalar} {D : Set Y} {z : Y} {v : Y} {C : ℝ}

theorem line_deriv (f : Smooth D F) {s : ℝ} (h : line z v s ∈ D) :
    HasDerivAt (fun t => F (line z v t)) (fderiv ℝ F (line z v s) v) s :=
  (f.diff h).hasFDerivAt.comp_hasDerivAt s (line_diff _ _ _)

theorem segment (f : Smooth D F) (h : ∀ s ∈ Icc (0:ℝ) 1, line z v s ∈ D)
    (p : ∀ s ∈ Icc (0:ℝ) 1, |fderiv ℝ F (line z v s) v| ≤ C) :
    |F (z+v)-F z| ≤ C := by
  have j := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s e => (line_deriv f (h s e)).hasDerivWithinAt)
    (fun s e => by rw [Real.norm_eq_abs]; exact p s e)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [line,Real.norm_eq_abs] using j

end Ricci5.Kummer.AxisChart
