import Ricci5.KummerProductAtlasAngle
import Ricci5.KummerBiholomorph
import Ricci5.KummerHeatGaugeConvert

/-! # Product charts with angle first and four real transverse coordinates -/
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

def line : ℝ ≃L[ℝ] CircleLine := LinearEquiv.toContinuousLinearEquiv {
  toFun r := WithLp.toLp 2 (fun _ => r)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; exact congrArg z (Subsingleton.elim _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

def group : (ComplexPlane × ℝ) ≃L[ℝ] Space5 :=
  ((ContinuousLinearEquiv.refl ℝ ComplexPlane).prodCongr line).trans fiveCoordinates

def flat : (ComplexPlane × ℝ) ≃L[ℝ] E := group.trans HeatGauge.eu

structure Site where
  index : ChartIndex
  avail : Nonempty index.domain
  arc : Arc

namespace Site
variable (a : Site)

def plane := @ChartIndex.chart _ a.index a.avail
def factors := a.plane.prod a.arc.map
def chart := a.factors.trans flat.toHomeomorph.toOpenPartialHomeomorph
def real := a.factors.trans group.toHomeomorph.toOpenPartialHomeomorph

theorem member : a.plane ∈ atlas ComplexPlane Resolved :=
  @ChartIndex.mem_atlas _ a.index a.avail

theorem domain : a.plane.target = a.index.domain :=
  @ChartIndex.chart_target _ a.index a.avail

theorem source (p : FiveManifold) : p ∈ a.chart.source ↔
    p.1 ∈ a.plane.source ∧ p.2 ∈ a.arc.map.source := by
  exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩

theorem target (x : E) : x ∈ a.chart.target ↔
    (flat.symm x).1 ∈ a.plane.target ∧ (flat.symm x).2 ∈ a.arc.map.target := by
  exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩

theorem eval (p : FiveManifold) : a.chart p = flat (a.plane p.1,a.arc.map p.2) := rfl

theorem back (x : E) :
    a.chart.symm x = (a.plane.symm (flat.symm x).1,Circle.exp (flat.symm x).2) :=
  Prod.ext rfl (a.arc.inv _)

theorem raw (p : FiveManifold) : a.chart p = HeatGauge.eu (a.real p) := rfl

theorem cover (p : FiveManifold) : ∃ a : Site, p ∈ a.chart.source := by
  obtain ⟨e,h⟩ := Arc.covers p.2
  obtain ⟨i,d,k⟩ := atlas_presentation (chart_mem_atlas ComplexPlane p.1)
  let a : Site := ⟨i,d,e⟩
  refine ⟨a,(a.source p).mpr ⟨?_,h⟩⟩
  have m := mem_chart_source ComplexPlane p.1
  rw [k] at m
  exact m

end Site

end Ricci5.ProductAtlas
