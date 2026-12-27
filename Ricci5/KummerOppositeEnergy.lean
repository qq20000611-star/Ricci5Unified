import Ricci5.EguchiHansonLimitRigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The affine pullback is an isometry for the cap cometric. This holds
also for points on the exceptional divisor, where the fibre vanishes. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric HodgeAffine HodgeOverlap EHMaximum

theorem opposite_energy {v : C2} (nz : v.1 ≠ 0) (w : C2) :
    HodgeOverlap.affineDualSquare 1 v ((HodgeOverlap.transition v).dual w) =
      HodgeOverlap.affineDualSquare 1 (affineChange v) w := by
  unfold affineDualSquare
  rw [dualSquare_change one_pos nz]
  apply congrArg (dualSquare 1 v)
  have agree (u : C2) :
      covalue v (toCoframe v ((transition v).dual w)) u =
        covalue v (pullCoeffs v (toCoframe (affineChange v) w)) u := by
    rw [← covalue_change nz, coframe_eval, coframe_eval, Frame.pair, tangent_eq nz]
  apply Prod.ext
  · have e := agree (horizontal v)
    rw [covalue, covalue, vertical_horizontal] at e
    simpa [horizontal] using e
  · have hp := Complex.ofReal_ne_zero.mpr (weight_pos v.1).ne'
    have e := agree alongFibre
    rw [covalue, covalue, vertical_fibre] at e
    simpa [alongFibre, hp] using e

end Ricci5.Kummer.RealGeometry
