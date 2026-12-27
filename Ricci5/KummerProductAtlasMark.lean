import Ricci5.KummerProductAtlasChange

/-! # Compatibility with the prescribed charted space on the five-manifold -/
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

namespace Site
variable {a b : Site} {p q : FiveManifold} {u v : E}

theorem forward (m : p ∈ a.chart.source) :
    ContDiffAt ℝ ∞ (a.real ∘ (chartAt Space5 p).symm) (chartAt Space5 p p) := by
  obtain ⟨r,s⟩ := (a.source _).mp m
  let c := chartAt ComplexPlane p.1
  let d := chartAt CircleLine p.2
  have h : p.1 ∈ c.source := mem_chart_source _ _
  have j : p.2 ∈ d.source := mem_chart_source _ _
  have e : c.symm (c p.1) ∈ a.plane.source := by rwa [c.left_inv h]
  have f : d.symm (d p.2) ∈ a.arc.map.source := by rwa [d.left_inv j]
  have g := ((atlas_change_analytic (chart_mem_atlas ComplexPlane p.1) a.member
    (c.map_source h) e).restrict_scalars ℝ).of_le (by simp : ∞ ≤ ⊤)
  have l := Arc.from_chart p.2 (d.map_source j) f
  have k : ContDiffAt ℝ ∞ (fun v : ProductCoordinates =>
      group (a.plane (c.symm v.1),a.arc.map (d.symm v.2))) (c p.1,d p.2) :=
    group.contDiff.contDiffAt.comp _ ((g.comp (f:=Prod.fst) (c p.1,d p.2) contDiffAt_fst).prodMk (l.comp (f:=Prod.snd) (c p.1,d p.2) contDiffAt_snd))
  let x := fiveCoordinates (c p.1,d p.2)
  have b := ContDiffAt.comp (f:=fiveCoordinates.symm) x
    (show ContDiffAt ℝ ∞ _ (fiveCoordinates.symm x) from by
      unfold x; rw [fiveCoordinates.symm_apply_apply]; exact k) fiveCoordinates.symm.contDiff.contDiffAt
  exact b

theorem inverse (m : p ∈ a.chart.source) :
    ContDiffAt ℝ ∞ (chartAt Space5 p ∘ a.real.symm) (a.real p) := by
  obtain ⟨r,s⟩ := (a.source _).mp m
  let c := chartAt ComplexPlane p.1
  let d := chartAt CircleLine p.2
  have h : a.plane.symm (a.plane p.1) ∈ c.source := by
    rw [a.plane.left_inv r]
    exact mem_chart_source _ _
  have j : Circle.exp (a.arc.map p.2) ∈ d.source := by
    rw [Arc.left s]
    exact mem_chart_source _ _
  have g := ((atlas_change_analytic a.member (chart_mem_atlas ComplexPlane p.1)
    (a.plane.map_source r) h).restrict_scalars ℝ).of_le (by simp : ∞ ≤ ⊤)
  have l := Arc.to_chart p.2 j
  have k : ContDiffAt ℝ ∞ (fun v : ComplexPlane × ℝ =>
      fiveCoordinates (c (a.plane.symm v.1),d (Circle.exp v.2))) (a.plane p.1,a.arc.map p.2) :=
    fiveCoordinates.contDiff.contDiffAt.comp _
      ((g.comp (f:=Prod.fst) (a.plane p.1,a.arc.map p.2) contDiffAt_fst).prodMk (l.comp (f:=Prod.snd) (a.plane p.1,a.arc.map p.2) contDiffAt_snd))
  let x := group (a.plane p.1,a.arc.map p.2)
  have b := ContDiffAt.comp (f:=group.symm) x
    (show ContDiffAt ℝ ∞ _ (group.symm x) from by
      unfold x; rw [group.symm_apply_apply]; exact k) group.symm.contDiff.contDiffAt
  refine b.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change fiveCoordinates (c (a.plane.symm (group.symm v).1),d (a.arc.map.symm (group.symm v).2)) = _
  rw [a.arc.inv]
  rfl

end Site

end Ricci5.ProductAtlas
