import Ricci5.KummerFrameRows
import Ricci5.EguchiHansonRealGram
import Ricci5.KummerCapCoercive
import Ricci5.KummerWeightedMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At a point in a bounded coordinate set, coercivity controls both
operators of the frozen cap frame, even for an unbounded test center. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight HodgeAffine EHMaximum.RealChart Schauder Concentration

theorem core_frame_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {p : C2} {h : ℝ} {x : E},
      h ≤ capTestRadius p → x ∈ closedBall (0:E) h →
      ‖coord (CenteredCap.location p x)‖ ≤ δ⁻¹ →
      ‖(CenteredCap.adapted p).tangent‖ ≤ M ∧ ‖(CenteredCap.adapted p).dual‖ ≤ M := by
  obtain ⟨C, hc, coercive⟩ := uniform_cap_coercive
  have compact := ((isCompact_closedBall (0:E) δ⁻¹).image coord.symm.continuous).prod
    (isCompact_closedBall (0:C2) 1)
  obtain ⟨A, upper⟩ := compact.exists_bound_of_continuousOn affine_energy_continuous.continuousOn
  let B := C * max δ A
  have pos : 0 < B := mul_pos hc (hd.trans_le (le_max_left _ _))
  refine ⟨2 * Real.sqrt B, by positivity, ?_⟩
  intro p h x small hx loc
  have row (w : C2) (hw : ‖w‖ ≤ 1) :
      realSquare ((CenteredCap.adapted p).dual w) ≤ B := by
    apply (coercive small x hx w).trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    have bound := upper (CenteredCap.location p x, w)
      ⟨⟨_, mem_closedBall_zero_iff.mpr loc, coord.symm_apply_apply _⟩,
        mem_closedBall_zero_iff.mpr hw⟩
    exact (le_abs_self _).trans (bound.trans (le_max_right _ _))
  exact frame_op_bound _ pos (row (1,0) (by simp [Prod.norm_def]))
    (row (0,1) (by simp [Prod.norm_def]))

end Ricci5.Kummer.RealGeometry
