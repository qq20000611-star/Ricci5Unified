import Ricci5.KummerCapLensMatrix

/-! # The anisotropic derivative on the resolved bundle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable {p q : C2}
  {x : E} {z : Y} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open CapScale (dilate)

def frame (r : ℝ) : E →L[ℝ] E := LinearMap.toContinuousLinearMap {
  toFun x := flat ((r⁻¹ • (lateral x).1,r • (lateral x).2),height x)
  map_add' := by
    intro x y
    rw [←map_add]
    simp [lateral,height]
  map_smul' := by
    intro c x
    rw [RingHom.id_apply,←map_smul]
    simp [lateral,height,mul_left_comm]
}

theorem apply_frame (r : ℝ) (p : C2) (s : ℝ) :
    frame r (flat (p,s)) = flat ((r⁻¹ • p.1,r • p.2),s) := by
  change flat ((r⁻¹ • (lateral _).1,r • (lateral _).2),height _) = _
  simp only [lateral,height,flat.symm_apply_apply]

theorem inverse (h : 0 < r) (x : E) : frame r⁻¹ (frame r x) = x := by
  rw [←BaseMetric.split x,apply_frame,apply_frame,inv_inv,smul_inv_smul₀ h.ne',
    inv_smul_smul₀ h.ne',Prod.mk.eta]

def basis (h : 0 < r) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (frame r).toLinearMap
    (show Function.Injective (frame r) from (Function.LeftInverse.injective (inverse h)))).toContinuousLinearEquiv

theorem frame_at (h : 0 < r) (p : C2) (s : ℝ) :
    frame r (flat (r • p,s)) = flat (dilate r p,s) := by
  rw [apply_frame,Prod.smul_fst,Prod.smul_snd,inv_smul_smul₀ h.ne',smul_smul,←pow_two]
  rfl

theorem frame_cont (h : 0 < r) : ContinuousAt frame r := by
  apply continuousAt_clm_apply.mpr
  intro x
  change ContinuousAt (fun m : ℝ => flat ((m⁻¹ • (lateral x).1,m • (lateral x).2),height x)) r
  fun_prop (disch:=exact h.ne')

end Ricci5.CapLens
