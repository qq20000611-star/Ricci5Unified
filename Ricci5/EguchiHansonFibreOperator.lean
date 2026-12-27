import Ricci5.EguchiHansonFibreLinear
import Ricci5.EguchiHansonFibreUnique

/-! Realization of the trace-free Eguchi--Hanson tensor Lichnerowicz
operator in the metric L² space used in the ancient heat argument.
Only symmetry and dissipativity are needed. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
variable {ha : 0<a} {v w u b : Fibre ha} {F G : Fin 3 → Field}

open Ricci5.Kummer.CapHeat

namespace FibreGraph

theorem add (r : FibreGraph v w F) (s : FibreGraph u b G) :
    FibreGraph (v+u) (w+b) (fun i => combine 1 1 (F i) (G i)) := by
  simpa only [one_smul] using r.lin s 1 1

theorem smul (r : FibreGraph v w F) (d : ℝ) :
    FibreGraph (d • v) (d • w) (fun i => combine d 0 (F i) (F i)) := by
  simpa only [zero_smul,add_zero] using r.lin r d 0

end FibreGraph

def tensorDomain (ha : 0<a) : Submodule ℝ (Fibre ha) where
  carrier := {v | ∃ w F, FibreGraph v w F}
  zero_mem' := ⟨0,0,FibreGraph.nil ha⟩
  add_mem' := by
    rintro v u ⟨w,F,r⟩ ⟨b,G,s⟩
    exact ⟨w+b,_,r.add s⟩
  smul_mem' := by
    rintro d v ⟨w,F,r⟩
    exact ⟨d • w,_,r.smul d⟩

theorem graph_exists (x : tensorDomain ha) : ∃ w F, FibreGraph (x : Fibre ha) w F := x.property

def tensorImage (x : tensorDomain ha) := (graph_exists x).choose

theorem image_graph (x : tensorDomain ha) : ∃ F, FibreGraph (x : Fibre ha) (tensorImage x) F :=
  (graph_exists x).choose_spec

def tensorLinear (ha : 0<a) : tensorDomain ha →ₗ[ℝ] Fibre ha where
  toFun := tensorImage
  map_add' x y := (image_graph (x+y)).choose_spec.unique
    ((image_graph x).choose_spec.add (image_graph y).choose_spec)
  map_smul' d x := (image_graph (d • x)).choose_spec.unique ((image_graph x).choose_spec.smul d)

def tensorOperator (ha : 0<a) : FibreOperator (Fibre ha) where
  domain := tensorDomain ha
  act := tensorLinear ha
  dissipative x := (image_graph x).choose_spec.dissipative
  symmetric x y := (image_graph x).choose_spec.symmetric (image_graph y).choose_spec

theorem FibreGraph.mem (r : FibreGraph v w F) : v∈(tensorOperator ha).domain := ⟨w,F,r⟩

theorem FibreGraph.action (r : FibreGraph v w F) (m : v∈(tensorOperator ha).domain) :
    (tensorOperator ha).act ⟨v,m⟩=w :=
  (image_graph (ha:=ha) ⟨v,m⟩).choose_spec.unique r

theorem tensorOperator_iff (m : v∈(tensorOperator ha).domain) :
    (tensorOperator ha).act ⟨v,m⟩=w ↔ ∃ F, FibreGraph v w F := by
  constructor
  · rintro rfl
    exact image_graph (ha:=ha) ⟨v,m⟩
  · rintro ⟨F,r⟩
    exact r.action m

end Ricci5.EguchiHanson.Link
