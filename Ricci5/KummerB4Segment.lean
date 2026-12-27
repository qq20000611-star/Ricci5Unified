import Ricci5.KummerB4SmoothBound

/-! # Four-point mean value bound for compositions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

namespace Segment
def mix (x y : E) (t : ℝ) := (1-t) • y + t • x

@[simp] theorem mix_zero (x y : E) : mix x y 0 = y := by simp [mix]
@[simp] theorem mix_one (x y : E) : mix x y 1 = x := by simp [mix]

theorem mix_bound (x y : E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖mix x y t‖ ≤ ‖x‖ + ‖y‖ := by
  simp only [mix,add_comm (‖x‖)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)
  · rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem mix_deriv (x y : E) (t : ℝ) : HasDerivAt (mix x y) (x-y) t := by
  have e := (((hasDerivAt_id' t).const_sub 1).smul_const y).add ((hasDerivAt_id' t).smul_const x)
  simpa only [neg_smul,one_smul,neg_add_eq_sub] using! e

theorem mix_pair (x y z u : E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖mix x y t - mix z u t‖ ≤ ‖x-z‖ + ‖y-u‖ := by
  have e : mix x y t - mix z u t = mix (x-z) (y-u) t := by unfold mix; module
  rw [e]
  exact mix_bound _ _ ht

theorem four {P : E → F} (a : Differentiable ℝ P)
    (x y z u : E) {C : ℝ}
    (e : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ P (mix x y t) (x-y) -
      fderiv ℝ P (mix z u t) (z-u)‖ ≤ C) :
    ‖(P x-P y) - (P z-P u)‖ ≤ C := by
  have j (r s : E) (t : ℝ) :=
    (a (mix r s t)).hasFDerivAt.comp_hasDerivAt (l:=P) t (mix_deriv r s t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => ((j x y t).sub (j z u t)).hasDerivWithinAt)
    (fun t ht => e t ⟨ht.1,ht.2.le⟩)
  simpa only [Pi.sub_apply,Function.comp_apply,mix_one,mix_zero,sub_sub_sub_comm (P x) (P z)]
    using h
end Segment

end Ricci5.Kummer.Residual
