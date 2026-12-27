import Ricci5.KummerReframeDerivative
import Ricci5.KummerOpticsRegular

/-! # All components of a tensor in normalized cap coordinates -/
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

def plate (b : Tip) (d : Bool) (U : Tensor) (t u : ℝ) (p : C2) : Fibre :=
  let x := realPoint b d p u
  (site b d (arc_at u).choose).pick x (U (t,x))

def record (a : ℝ) (b : Tip) (d : Bool) (U : Tensor) (t u : ℝ) (p : C2) :=
  assign (frame a) (plate b d U t u (dilate a p))

theorem slice_at (b : Tip) (d : Bool) (U : Tensor) (t u : ℝ) (p : C2) :
    live (CapLens.slice b d U) (t,flat (p,u)) = plate b d U t u p := by
  funext j
  simp only [live,CapLens.slice,CapLens.point,plate,lateral,height,flat.symm_apply_apply]

theorem carry_at (h : 0 < a) (b : Tip) (d : Bool) (U : Tensor) (t u : ℝ) (p : C2) :
    live (CapLens.carry a b d U) (t,flat (a • p,u)) = record a b d U t u p := by
  rw [CapLens.carry_at]
  change assign _ (live _ (t,frame a (flat (a • p,u)))) = _
  rw [CapLens.frame_at h,slice_at]
  rfl

theorem compare (h : p ∈ affineDomain) (m : q ∈ affineDomain)
    (e : realPoint b d p u = realPoint b i q v) (U : Tensor) (t : ℝ) :
    plate b d U t u p = assign ((site b d (arc_at u).choose).jac
      (site b i (arc_at v).choose) (realPoint b d p u)) (plate b i U t v q) := by
  have a := entry b d h (arc_at u).choose_spec
  have k := entry b i m (arc_at v).choose_spec
  rw [←e] at k
  have g := Site.pick_convert a k ((site b i (arc_at v).choose).pick
    (realPoint b d p u) (U (t,realPoint b d p u)))
  rw [LinearEquiv.symm_apply_apply] at g
  simp only [plate,←e]
  exact g

theorem circle (h : p ∈ affineDomain) (m : Circle.exp u = Circle.exp v)
    (b : Tip) (d : Bool) (U : Tensor) (t : ℝ) :
    plate b d U t u p = plate b d U t v p := by
  have e : realPoint b d p u = realPoint b d p v := Prod.ext rfl m
  have k := entry b d h (arc_at v).choose_spec
  rw [←e] at k
  rw [compare h h e,CapLens.flat_jac (entry b d h (arc_at u).choose_spec) k,assign_id]

theorem resize (h : 0 < r) (m : dilate a p ∈ affineDomain) (k : Circle.exp u = Circle.exp v)
    (b : Tip) (d : Bool) (U : Tensor) (t : ℝ) :
    record a b d U t u p = assign (frame (a/r)) (record r b d U t v (dilate (a/r) p)) := by
  rw [record,record,dilate_reframe h,←assign_comp,frames_div h,circle m k]

end Ricci5.Reframe
