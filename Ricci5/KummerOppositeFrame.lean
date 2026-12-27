import Ricci5.KummerFrameRows
import Ricci5.KummerWideCapCoercive
import Ricci5.KummerOppositeEnergy
import Ricci5.KummerWeightedMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Control both Jacobians on the other affine chart by the size of
the *target* point only. The original frame centre can be unbounded. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight HodgeAffine Schauder Concentration

private theorem paired_frame (F G : Frame) : ∃ T : Frame,
    T.tangent = F.tangent.comp G.tangent ∧ T.dual = G.dual.comp F.dual := by
  refine ⟨⟨F.base*G.base,F.shear*G.base + F.fibre*G.shear,F.fibre*G.fibre⟩,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,Frame.tangent_apply,Frame.tangent_apply,Frame.tangent_apply]
    apply Prod.ext <;> dsimp only <;> ring
  · apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply,Frame.dual_apply,Frame.dual_apply,Frame.dual_apply]
    apply Prod.ext <;> dsimp only <;> ring

theorem opposite_frame_bound {B : ℝ} (hb : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {p : C2} {h : ℝ} {x : E},
      h ≤ capTestRadius p → x ∈ closedBall (0:E) (2*h) →
      (CenteredCap.location p x).1 ≠ 0 → ‖affineChange (CenteredCap.location p x)‖ ≤ B →
      ‖(HodgeOverlap.transition (CenteredCap.location p x)).tangent.comp
        (CenteredCap.adapted p).tangent‖ ≤ M ∧
      ‖(CenteredCap.adapted p).dual.comp
        (HodgeOverlap.transition (CenteredCap.location p x)).dual‖ ≤ M := by
  obtain ⟨C,hc,coercive⟩ := wide_cap_coercive
  have compact := (isCompact_closedBall (0:C2) B).prod (isCompact_closedBall (0:C2) 1)
  obtain ⟨A,upper⟩ := compact.exists_bound_of_continuousOn affine_energy_continuous.continuousOn
  let K := C * max B A
  have pos : 0 < K := mul_pos hc (hb.trans_le (le_max_left _ _))
  refine ⟨2 * Real.sqrt K, by positivity, ?_⟩
  intro p h x small hx nz loc
  let v := CenteredCap.location p x
  obtain ⟨T,tan,dual⟩ := paired_frame (HodgeOverlap.transition v) (CenteredCap.adapted p)
  have row (w : C2) (hw : ‖w‖ ≤ 1) : realSquare (T.dual w) ≤ K := by
    rw [dual,ContinuousLinearMap.comp_apply]
    apply (coercive small x hx _).trans
    rw [opposite_energy nz]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have bound := upper (affineChange v,w)
      ⟨mem_closedBall_zero_iff.mpr loc,mem_closedBall_zero_iff.mpr hw⟩
    exact (le_abs_self _).trans (bound.trans (le_max_right _ _))
  rw [← tan,← dual]
  exact frame_op_bound T pos (row (1,0) (by simp [Prod.norm_def]))
    (row (0,1) (by simp [Prod.norm_def]))

end Ricci5.Kummer.RealGeometry
