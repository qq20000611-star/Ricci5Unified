import Ricci5.KummerProductAtlasAtlas

/-! # Compatibility of the operators on five-dimensional overlaps -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

open AtlasHeat Parametrix

variable {T α : ℝ} {z : Y} {a b : Site} {p : ℝ × FiveManifold} {U W : Tensor}

def action (U W : Tensor) (a : Site) (T t : ℝ) (x : E) :=
  heat T (a.take W) (layer (a.take U)) (raise (a.take U)) (t,x)

theorem local_op (s : At T (localFrame U a) W p) :
    (localFrame U a).op T W p =
    (a.pick p.2).symm (action U W a T p.1 (a.chart p.2)) :=
  congrArg (a.pick p.2).symm
    (heat_op (layer (a.take U)) (raise (a.take U)) (U:=a.take W)
      (z:=(p.1,a.chart p.2)) (T:=T) s)

theorem Admissible.compatible (h : Admissible T α U) : h.atlas.Compatible := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ⟨t,x⟩ d f g W s
  have m : x ∈ a.chart.source := (localFrame U a).source.mp f
  have n : x ∈ b.chart.source := (localFrame U b).source.mp g
  obtain ⟨A,C,_⟩ := h.point a (t,a.chart x) (a.chart.map_source m) d.1
  let r := Site.step m n
  have e := Site.step_map m n t
  have l : (r.map t).2 ∈ b.chart.target := by rw [show r.map t = _ from e]; exact b.chart.map_source n
  obtain ⟨B,D,_⟩ := h.point b (r.map t) l d.1
  have k := h.transfer f g s
  have k' : ∀ c, Smooth T (b.take W c) (r.map t) := by
    rw [show r.map t = _ from e]; exact k
  have j : ∀ c, Smooth T (a.take W c) (t,a.chart x) := s
  have v := (Site.transports m n W).heat_eq (G:=layer (a.take U))
    (H:=layer (b.take U)) (B:=raise (a.take U)) (D:=raise (b.take U))
    h.time (t:=t) d.1 j k' ((Site.transports m n U).jet A B)
      (layer_metric A C) (layer_metric B D)
  rw [e] at v
  rw [local_op s,local_op k]
  apply (a.pick x).injective
  change a.pick x ((a.pick x).symm _) = a.pick x ((b.pick x).symm _)
  rw [LinearEquiv.apply_symm_apply,Site.pick_convert m n]
  exact v

end Ricci5.ProductAtlas
