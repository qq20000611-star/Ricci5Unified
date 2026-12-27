import Ricci5.KummerPipeZero

/-! # Lifting a transverse coordinate change to the full product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

def extend (f : C2 → C2) (x : E) := flat (f (lateral x),height x)
def lift (D : C2 →L[ℝ] C2) : End :=
  flat.toContinuousLinearMap.comp
    ((D.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp flat.symm.toContinuousLinearMap)

omit [FlatShape] in
theorem lifted (D : C2 →L[ℝ] C2) (x : E) : lift D x = flat (D (lateral x),height x) := rfl

omit [FlatShape] in
theorem smooth (h : ContDiffAt ℝ ∞ f (lateral x)) :
    ContDiffAt ℝ ∞ (extend f) x := by
  have a : ContDiffAt ℝ ∞ lateral x := by unfold lateral; fun_prop
  unfold extend height; exact flat.contDiff.contDiffAt.comp x
    ((h.comp x a).prodMk (by fun_prop))

omit [FlatShape] in
theorem differential (h : DifferentiableAt ℝ f (lateral x)) :
    fderiv ℝ (extend f) x = lift (fderiv ℝ f (lateral x)) := by
  have v : HasFDerivAt (Prod.map f id) ((fderiv ℝ f (lateral x)).prodMap
      (ContinuousLinearMap.id ℝ ℝ)) (flat.symm x) :=
    HasFDerivAt.prodMap (flat.symm x) h.hasFDerivAt (hasFDerivAt_id _)
  exact (flat.hasFDerivAt.comp x (v.comp x flat.symm.hasFDerivAt)).fderiv

end Ricci5.Untwist
