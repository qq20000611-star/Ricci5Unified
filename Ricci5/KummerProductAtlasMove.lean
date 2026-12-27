import Ricci5.KummerProductAtlasReflection
import Ricci5.KummerProductAtlasDerivative

/-! # Half-period translations and axial reflection in matched product charts -/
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

def travel (g : G) (p : FiveManifold) : FiveManifold :=
  (resolvedShift g.toAdd.1 p.1,mirror g p.2)

theorem travel_comp (g h : G) (p : FiveManifold) :
    travel h (travel g p) = travel (g*h) p := by
  apply Prod.ext _ (mirror_comp g h p.2)
  change resolvedShift _ (resolvedShift _ _) = resolvedShift (g.toAdd.1+h.toAdd.1) _
  rw [add_comm,resolvedShift_add]

def turn (g : G) : E ≃L[ℝ] E :=
  (flat.symm.trans ((ContinuousLinearEquiv.refl ℝ ComplexPlane).prodCongr (angle g))).trans flat

omit [FlatShape] in
theorem turn_flat (g : G) (v : ComplexPlane) (t : ℝ) :
    turn g (flat (v,t)) = flat (v,angle g t) := by simp [turn]

omit [FlatShape] in
theorem turn_comp (g h : G) (u : E) :
    turn h (turn g u) = turn (g*h) u := by
  obtain ⟨⟨v,t⟩,rfl⟩ := flat.surjective u
  rw [turn_flat,turn_flat,turn_flat,angle_comp]

namespace Site
variable {a : Site} {p : FiveManifold}

def moved (a : Site) (g : G) : Site where
  index := a.index.shifted g.toAdd.1
  avail := by rw [ChartIndex.shifted_domain]; exact a.avail
  arc := moveArc g a.arc

theorem match_plane (g : G) {p : Resolved} (h : p ∈ a.plane.source) :
    resolvedShift g.toAdd.1 p ∈ (a.moved g).plane.source ∧
    (a.moved g).plane (resolvedShift g.toAdd.1 p) = a.plane p := by
  let _ := a.avail
  let _ := (a.moved g).avail
  obtain ⟨x,rfl⟩ := a.index.source_rep h
  rw [a.index.shifted_param]
  exact ⟨(a.moved g).index.param_mem_source _,
    ((a.moved g).index.chart_param (a.index.shiftInput g.toAdd.1 x)).trans
      (a.index.chart_param x).symm⟩

theorem matched (g : G) (h : p ∈ a.chart.source) :
    travel g p ∈ (a.moved g).chart.source ∧
    (a.moved g).chart (travel g p) = turn g (a.chart p) := by
  obtain ⟨e,m⟩ := (a.source p).mp h
  obtain ⟨k,d⟩ := match_plane g e
  obtain ⟨u,l⟩ := arc_eval g m
  refine ⟨((a.moved g).source _).mpr ⟨k,u⟩,?_⟩
  rw [a.eval,turn_flat]
  exact congrArg flat (Prod.ext d l)

end Site

end Ricci5.ProductAtlas
