import Ricci5.KummerCapReadCut

/-! # Uniform cap sites with arbitrary axial arcs -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

theorem nonempty (b : Tip) (d : Bool) : Nonempty (ChartIndex.cap b d).domain := by
  refine ⟨⟨(0,0),?_⟩⟩
  have h := sq_pos_of_pos coreRadius_pos
  change ‖(0:ℂ)‖ * (1+Complex.normSq 0) < _
  simpa using h

def site (b : Tip) (d : Bool) (a : Arc) : Site := ⟨.cap b d,nonempty b d,a⟩

theorem site_target (a : Arc) (b : Tip) (d : Bool) :
    (site b d a).plane.target = affineDomain := (site b d a).domain

theorem place (b : Tip) (d : Bool) (h : p ∈ affineDomain) (m : r ∈ a.map.target) :
    flat (p,r) ∈ (site b d a).chart.target := by
  rw [Site.target,flat.symm_apply_apply,site_target]
  exact ⟨h,m⟩

def realPoint (b : Tip) (d : Bool) (p : C2) (r : ℝ) : FiveManifold :=
  ((site b d (arc_at 0).choose).plane.symm p,Circle.exp r)

theorem realPoint_eq (b : Tip) (d : Bool) (a : Arc) (p : C2) (r : ℝ) :
    (site b d a).chart.symm (flat (p,r)) = realPoint b d p r := by
  change ((site b d a).plane.symm (flat.symm (flat (p,r))).1,
    a.map.symm (flat.symm (flat (p,r))).2) = _
  rw [flat.symm_apply_apply,a.inv]
  rfl

theorem entry (b : Tip) (d : Bool) (h : p ∈ affineDomain) (m : r ∈ a.map.target) :
    realPoint b d p r ∈ (site b d a).chart.source :=
  (realPoint_eq b d a p r) ▸ (site b d a).chart.map_target (place b d h m)

theorem actual (b : Tip) (d : Bool) (h : p ∈ affineDomain) (r : ℝ) :
    (realPoint b d p r).1 = chartParam b d ⟨p,h⟩ :=
  @ChartIndex.chart_symm_param _ (.cap b d) (nonempty b d) ⟨p,h⟩

end Ricci5.CapRead
