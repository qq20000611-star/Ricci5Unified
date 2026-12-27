import Ricci5.KummerReframeSwitch

/-! # Exact change of frames from a punctured exterior measurement into a cap -/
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

open CapRead (realPoint site entry)
open Outside (Stem Above ρ)
variable [FlatShape] {U : Tensor} {c c' : Arc}

open Outside (component)
open Kummer.EHBolt Kummer.Forms

theorem project (h : Stem x b (a • p) d) (m : 0 < a) (e : lead d p ≠ 0)
    (U : Tensor) (t : ℝ) :
    live (component U) (t,x) =
      assign (lift (fderiv ℝ (encodeFlat d) p)) (record a b d U t (x 0) (encodeFlat d p)) := by
  obtain ⟨A,u,j⟩ := Outside.reader h.pos
  have k := (arc_at (x 0)).choose_spec
  have f : A.jac (site b d (arc_at (x 0)).choose) (Outside.project x) =
      lift (fderiv ℝ (encodeFlat d) (a • p)) :=
    ContinuousLinearMap.ext (h.jac j k)
  rw [h.read j k,f,encode_jac m e,assign_comp,h.present,encode m,size_eq]
  rfl

theorem affine (j : Above x b (a • p)) (m : 0 < a) (e : lead d p ≠ 0)
    (k : flatNorm (a • p) < coreRadius^2) (U : Tensor) (t : ℝ) :
    live (component U) (t,x) =
      assign (lift (fderiv ℝ (encodeFlat d) p)) (record a b d U t (x 0) (encodeFlat d p)) := by
  apply project _ m e
  have u : 0 < flatNorm (a • p) := by
    rw [←(encode_pullbacks d (lead_ne m e)).1]
    exact radiusSq_pos (Collar.normal (lead_ne m e))
  have v := j.rho.2 (((Real.sqrt_le_left coreRadius_pos.le).mpr k.le).trans Outer.core_injective)
  exact ⟨v.symm ▸ Real.sqrt_pos.mpr u,j,lead_ne m e,k⟩

theorem leaf {k : ℂ} (l : k ≠ 0) (h : p.2 ≠ 0) (d : Bool) :
    lead d (capLift d k p) ≠ 0 := by
  rw [capLift,lead_flatPair]
  intro r
  exact h (by simpa [r] using (localRoot_sq l h).symm)

theorem branch {k : ℂ} (l : k ≠ 0) (h : p.2 ≠ 0) (d : Bool) (f : DifferentiableAt ℝ (capLift d k) p) :
    (lift (fderiv ℝ (encodeFlat d) (capLift d k p))).comp
      (lift (fderiv ℝ (capLift d k) p)) = ContinuousLinearMap.id ℝ E := by
  have g := (lift_encode_germ d l h).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ ((encode_smooth (leaf l h d)).differentiableAt (by norm_num))
    f,fderiv_id] at g
  rw [comp,g,lift_id]

theorem exterior {k : ℂ} (l : k ≠ 0) (h : p.2 ≠ 0) (m : 0 < a)
    (f : DifferentiableAt ℝ (capLift d k) p) (j : Above x b (a • capLift d k p)) (s : dilate a p ∈ affineDomain)
    (U : Tensor) (t : ℝ) :
    record a b d U t (x 0) p =
      assign (lift (fderiv ℝ (capLift d k) p)) (live (component U) (t,x)) := by
  have e : flatNorm (a • capLift d k p) < coreRadius^2 := by
    rw [Annular.flatNorm_scale,lift_norm d l h,←CapScale.dilate_radius]; exact s
  have c : encodeFlat d (capLift d k p) = p := (lift_encode_germ d l h).self_of_nhds
  rw [affine j m (leaf l h d) e,c,←assign_comp,branch l h d f,assign_id]

end Ricci5.Reframe
