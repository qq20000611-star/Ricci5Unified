import Ricci5.KummerB4Algebra

/-! # Uniform composition with smooth finite dimensional operations -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

open Metric

theorem compact_bounds {P : E → F} (u : ContDiff ℝ 1 P) (R : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ x, ‖x‖ ≤ R → ‖P x‖ ≤ K) ∧
      ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖P x - P y‖ ≤ K * ‖x - y‖ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  have c := isCompact_closedBall (0:E) R
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn u.continuous.continuousOn
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn (u.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max 1 (max A B),le_max_left _ _,fun x hx => ?_, fun x y hx hy => ?_⟩
  · exact (a x (by simpa using hx)).trans ((le_max_left _ B).trans (le_max_right _ _))
  · apply (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => u.differentiable one_ne_zero z) _ (by simpa using hy) (by simpa using hx)
    intro z hz
    exact (b z hz).trans ((le_max_right A _).trans (le_max_right _ _))

theorem H.smooth {P : E → F} (h : H d 1 f) (u : ContDiff ℝ 1 P) :
    H d 1 (fun x => P (f x)) := by
  obtain ⟨K,k,A,B⟩ := compact_bounds u h.cost
  refine ⟨K*h.cost,one_le_mul_of_one_le_of_one_le k h.one,fun x => ?_,fun i => ?_⟩
  · simp only [Pi.one_apply,mul_one]
    exact (A _ (h.val_one x)).trans (le_mul_of_one_le_right (by linarith) h.one)
  · simp only [Pi.one_apply,mul_one,mul_assoc]
    exact (B _ _ (h.val_one _) (h.val_one _)).trans
      (mul_le_mul_of_nonneg_left (h.diff_one i) (by linarith))

end Ricci5.Kummer.Residual
