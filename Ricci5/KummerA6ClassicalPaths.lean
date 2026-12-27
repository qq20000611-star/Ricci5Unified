import Ricci5.KummerA6Exponent

/-! # Classical solutions yield admissible paths on interior compact time strips -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

theorem smooth_path {r : ℝ → E} (d : ContinuousOn r (Icc a b))
    (h : ∀ t ∈ Icc a b, HasDerivAt f (r t) t) :
    ∃ C, Path a b 1 C f := by
  obtain ⟨Q,w⟩ := isCompact_Icc.exists_bound_of_continuousOn d
  refine ⟨max Q 0,zero_lt_one,le_max_right _ _,?_⟩
  intro x i y j
  rw [Real.rpow_one,←Real.norm_eq_abs]
  apply (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le _ _ i j
  · exact fun t k => (h t k).differentiableAt
  · intro t k
    rw [(h t k).deriv]
    exact (w t k).trans (le_max_left _ _)

theorem compose {v : E} (L : E →L[ℝ] F) (d : HasDerivAt f v x) :
    HasDerivAt (fun t => L (f t)) (L v) x := by
  have z := (hasDerivAt_const x L).clm_apply d
  rw [zero_apply,zero_add] at z
  exact z

end Young

end Ricci5.A6
