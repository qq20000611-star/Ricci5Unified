import Ricci5.KummerPortalLaw
import Ricci5.KummerCapLensBolt
import Ricci5.KummerCapLensTransfer
import Ricci5.KummerReframeScale

/-! # The actual cap magnification on the transverse affine chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}

open CapScale (dilate)
open Mark (Band)

def axes (r : ℝ) : C2 →L[ℝ] C2 :=
  r⁻¹ • Reframe.size r

omit [FlatShape] in
theorem apply_axes (r : ℝ) (p : C2) : axes r p = r⁻¹ • dilate r p := rfl

omit [FlatShape] in
theorem scales (k : 0 < r) (p : C2) : axes r (r • p) = dilate r p := by
  rw [map_smul,apply_axes,smul_inv_smul₀ k.ne']

omit [FlatShape] in
theorem inverse (k : 0 < r) (p : C2) : axes r⁻¹ (axes r p) = p := by
  simp only [apply_axes,dilate,Prod.smul_mk,inv_inv,inv_pow,smul_smul]
  congr 1
  · rw [mul_inv_cancel₀ k.ne',one_smul]
  · rw [show r*((r^2)⁻¹*(r⁻¹*r^2))=1 by field_simp,one_smul]

omit [FlatShape] in
theorem bridge (k : 0 < r) (x : E) :
    Canvas.Bridge (CapLens.step x k) 1 (axes r) := by
  refine ⟨one_pow _,(axes r).contDiff.contDiffAt,Eventually.of_forall fun p => ?_⟩
  change CapLens.frame r _ = Canvas.point (height (CapLens.frame r x)) _
  rw [Canvas.point_apply,Canvas.point_apply,CapLens.apply_frame,(CapLens.tangent k _).2]
  simp only [Mount.map,one_mul,apply_axes,dilate,Prod.smul_mk,smul_smul]
  rw [show r⁻¹*r^2=r by field_simp]

end Ricci5.Portal
