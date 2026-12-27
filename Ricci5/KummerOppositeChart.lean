import Ricci5.KummerCoreFrame
import Ricci5.KummerCoreRow
import Ricci5.KummerHodgeOverlapJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Complex model coordinates on the other affine chart. No physical
cutoff is imposed when differentiating these maps. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

def oppositeDual (p : C2) (x : E) :=
  (CenteredCap.adapted p).dual.comp (HodgeOverlap.transition (CenteredCap.location p x)).dual

def across (p y : C2) := affineChange (CenteredCap.point p y)

def acrossDual (p y : C2) :=
  (CenteredCap.adapted p).dual.comp (HodgeOverlap.transition (CenteredCap.point p y)).dual

theorem model_point_deriv (p y : C2) :
    HasFDerivAt (CenteredCap.point p) (CenteredCap.adapted p).tangent y :=
  (CenteredCap.adapted p).tangent.hasFDerivAt.const_add p

theorem across_deriv {p y : C2} (nz : (CenteredCap.point p y).1 ≠ 0) :
    HasFDerivAt (across p) ((HodgeOverlap.transition (CenteredCap.point p y)).tangent.comp
      (CenteredCap.adapted p).tangent) y := by
  rw [HodgeOverlap.tangent_eq nz]
  exact ((affineChange_analytic nz).differentiableAt (by simp)).hasFDerivAt.comp y
    (model_point_deriv p y)

theorem acrossDual_diff {p y : C2} (nz : (CenteredCap.point p y).1 ≠ 0) :
    DifferentiableAt ℂ (acrossDual p) y := by
  have hp := (model_point_deriv p y).differentiableAt
  have hn := pow_ne_zero 2 nz
  let a := ContinuousLinearMap.fst ℂ ℂ ℂ
  let b := ContinuousLinearMap.snd ℂ ℂ ℂ
  let Z : C2 →L[ℂ] ℂ := 0
  have eq : acrossDual p = fun u =>
      let v := CenteredCap.point p u
      (CenteredCap.adapted p).dual.comp
        ((-((v.1^2)⁻¹)) • a.prod Z + (2*v.1*v.2) • b.prod Z + (v.1^2) • Z.prod b) := by
    funext u
    unfold acrossDual
    congr 1
    apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext <;> simp [Frame.dual_apply,HodgeOverlap.transition,a,b,Z]
  rw [eq]
  dsimp only
  fun_prop (disch := assumption)

end Ricci5.Kummer.RealGeometry
