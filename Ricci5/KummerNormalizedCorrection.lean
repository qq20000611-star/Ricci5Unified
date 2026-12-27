import Ricci5.KummerGeometricWedge
import Ricci5.KummerNonlinearBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! One neighborhood for the nonlinear wedge correction of the genuine
cohomologically normalized Kummer triple in all the fixed surface charts. -/
noncomputable section
open Set Metric Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace Ricci5.Kummer.Forms.Gram.Nonlinear
open PeriodFrame CapVolume

theorem solve_normalized_marked :
    ∃ r b : ℝ, 0<r ∧ 0<b ∧ ∀ R∈Ioo (0:ℝ) r, ∀ M : Marking,
    M.scale.a=R^8 → M.scale.S=R^2 → ∀ p : Period, 0<horizontal p → M.rotation=PeriodFrame.lift p →
    ∀ (y : Resolved) (F : SurfaceFrame y), y∈F.index.active M.scale.S → ∀ B : Mat, ‖B‖<b →
      let Q := normalized (basisChange M.scale p*geometricInFrame M F*(basisChange M.scale p).transpose)
      let A := selfDualCorrection (Q-1) B
      A.IsSymm ∧ A.trace=0 ∧ tracefree ((1+A)*Q*(1+A).transpose-B*B.transpose)=0 := by
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp full_wedge
  obtain ⟨r,hr,hs⟩ := uniform_ratio_deviation hb
  refine ⟨r,b,hr,hb,fun R hR M ha hS p hh rot y F hf B hB => ?_⟩
  have hp : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  rw [geometricInFrame_eq M hh rot F hf,basisChange_congruence M.scale hp]
  let d := M.scale.relativeDensity y/mean M.scale
  let D := deviation d p
  have hd : ‖D‖<b := hs R hR M.scale ha hS p hp y
  have verified := h (mem_ball_zero_iff.mpr (show ‖(D,B)‖<b from max_lt hd hB)) (deviation_symm d p)
  have eqn : 1+D=normalized (raw d p) := by dsimp [D,deviation]; abel
  dsimp only at verified
  rw [eqn] at verified
  exact verified

end Ricci5.Kummer.Forms.Gram.Nonlinear
