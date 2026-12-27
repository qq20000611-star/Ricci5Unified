import Ricci5.KummerCapLensFrame
import Ricci5.KummerHorizonRepresentative

/-! # Normalized Jacobians on the product of the affine plane with the axis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reframe

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix
open CapScale (dilate)
open BaseMetric (lateral height)
open CapLens (frame)
variable {x y : E} {f g : C2 → C2} {A B : C2 →L[ℝ] C2} {p q : C2} {b : Tip} {d i : Bool}
    {s t u v a r : ℝ} {z : Y}

def lift (A : C2 →L[ℝ] C2) : E →L[ℝ] E :=
  flat.toContinuousLinearMap.comp
    ((A.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp flat.symm.toContinuousLinearMap)

theorem apply_lift (A : C2 →L[ℝ] C2) (x : E) :
    lift A x = flat (A (lateral x),height x) := rfl

theorem comp (A B : C2 →L[ℝ] C2) :
    (lift A).comp (lift B) = lift (A.comp B) := by
  apply ContinuousLinearMap.ext
  intro y
  simp only [ContinuousLinearMap.comp_apply,apply_lift,lateral,height,flat.symm_apply_apply]

@[simp] theorem lift_id : lift (ContinuousLinearMap.id ℝ C2) = ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext BaseMetric.split

@[fun_prop] theorem smooth : ContDiff ℝ ∞ lift := by
  apply contDiff_clm_apply_iff.mpr
  intro x
  simp only [apply_lift]
  fun_prop

theorem frames (a r : ℝ) : (frame a).comp (frame r) = frame (a*r) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [←BaseMetric.split x,ContinuousLinearMap.comp_apply,CapLens.apply_frame,CapLens.apply_frame,
    CapLens.apply_frame,smul_smul,smul_smul,mul_inv]

theorem frames_div (h : 0 < r) (a : ℝ) :
    (frame r).comp (frame (a/r)) = frame a := by rw [frames,mul_div_cancel₀ _ h.ne']

theorem dilate_comp (a r : ℝ) (p : C2) : dilate a (dilate r p) = dilate (a*r) p := by
  simp only [dilate,smul_smul,mul_pow]

theorem dilate_reframe (h : 0 < r) (a : ℝ) (p : C2) :
    dilate r (dilate (a/r) p) = dilate a p := by rw [dilate_comp,mul_div_cancel₀ _ h.ne']

end Ricci5.Reframe
