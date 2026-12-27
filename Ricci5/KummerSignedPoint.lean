import Ricci5.KummerSignedRoot
import Ricci5.EguchiHansonCenteredFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The derivative of the signed complex lift in centered variables
is an actual inverse of the encoding on the frozen tangent frame. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CenteredCap

theorem signedLift_point_analytic {p y a : C2} {i : Bool}
    (hy : (point p y).2 / (lead i a)^2 ∈ Complex.slitPlane) :
    ContDiffAt ℂ ⊤ (signedLift i a ∘ point p) y := by
  have sm : ContDiffAt ℂ ⊤ (point p) y :=
    contDiffAt_const.add (adapted p).tangent.contDiff.contDiffAt
  exact (signedLift_analytic hy).comp y sm

theorem signedLift_point_deriv {p y a : C2} {i : Bool} (ha : lead i a ≠ 0)
    (hy : (point p y).2 / (lead i a)^2 ∈ Complex.slitPlane) :
    let F := signedLift i a ∘ point p
    (fderiv ℂ (encodeFlat i) (F y)).comp (fderiv ℂ F y) = (adapted p).tangent := by
  have hd : HasFDerivAt (point p) (adapted p).tangent y :=
    (adapted p).tangent.hasFDerivAt.const_add p
  have hl := ((signedLift_analytic hy).differentiableAt (by simp)).hasFDerivAt.comp y hd
  dsimp only
  rw [hl.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact encode_signedLift_deriv ha hy ((adapted p).tangent v)

end Ricci5.Kummer.RealGeometry
