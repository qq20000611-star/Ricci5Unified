import Mathlib.Analysis.Calculus.MeanValue

/-! The mean value inequality transfers a uniform derivative error on a
closed real ball to the difference quotient across its radius. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

theorem slope_error_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a t B : ℝ} {d : F} (hne : a ≠ t)
    (h : ∀ z ∈ closedBall t (dist a t), HasDerivAt f (g z) z)
    (b : ∀ z ∈ closedBall t (dist a t), ‖g z - d‖ ≤ B) :
    ‖(a-t)⁻¹ • (f a - f t) - d‖ ≤ B := by
  have diff (z : ℝ) (hz : z ∈ closedBall t (dist a t)) :
      HasDerivAt (fun x => f x - x • d) (g z - d) z := by
    simpa only [one_smul] using! (h z hz).sub ((hasDerivAt_id' z).smul_const d)
  have bound := (convex_closedBall t (dist a t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun z => g z - d) (fun z hz => (diff z hz).hasDerivWithinAt) b
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  have nz := sub_ne_zero.mpr hne
  rw [sub_sub_sub_comm,← sub_smul] at bound
  calc
    _ = ‖(a-t)⁻¹ • (f a - f t - (a-t) • d)‖ := by rw [smul_sub _ (f a - f t),inv_smul_smul₀ nz]
    _ ≤ B := by
      rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nz),mul_comm]
      exact bound

end Ricci5.Kummer.RealGeometry
