import Ricci5.KummerHeatJetEvaluation

/-! # First order realization for quantities without individual time derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatJet

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Compensate
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {u v : Jet a}

structure Match (z : Y) (F : Field) (u : Jet a) : Prop where
  differentiable : SpatialAt F z
  value : F z = u.v
  space : ∀ i, ds i F z = u.d i

namespace Match

theorem zero : Match z (fun _ => 0) (0 : Jet a) := by
  refine ⟨differentiableAt_const _,rfl,fun i => ?_⟩
  simp [ds,show slice (fun _ => 0) z.1 = (fun _ => 0) from rfl]

variable (p : Match z F u) (r : Match z G v)
include p r

theorem add : Match z (F+G) (u+v) := by
  refine ⟨DifferentiableAt.add p.differentiable r.differentiable,?_,fun i => ?_⟩
  · simp [p.value,r.value]
  have e : ds i (F+G) z = ds i F z + ds i G z := dx_add p.differentiable r.differentiable i
  simp [e,p.space,r.space]

theorem mul : Match z (F*G) (u*v) := by
  refine ⟨DifferentiableAt.mul p.differentiable r.differentiable,?_,fun i => ?_⟩
  · simp [p.value,r.value]
  have e : ds i (F*G) z = ds i F z * G z + F z * ds i G z :=
    dx_mul p.differentiable r.differentiable i
  simp [e,p.value,r.value,p.space,r.space]

end Match

theorem Match.total {I : Type*} [Fintype I] {f : I → Field} {v : I → Jet a}
    (p : ∀ i, Match z (f i) (v i)) :
    Match z (fun y => ∑ i, f i y) (∑ i, v i) := by
  classical
  have r (l : Finset I) : Match z (fun y => ∑ i ∈ l, f i y) (∑ i ∈ l, v i) := by
    induction l using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Match.zero
    | insert i l e h => simp only [Finset.sum_insert e]; exact (p i).add h
  exact r _

theorem Match.code_eq (h : Match z F u) (w : q.principal T F z = u.op)
    (e : a = symbol q z) : HEq (code T q z F) u := by
  subst a
  exact heq_of_eq (Jet.ext h.value (funext h.space) w)

theorem of_match {w : Jet (symbol q z)} (h : Match z F w)
    (e : q.principal T F z = w.op) : code T q z F = w :=
  Jet.ext h.value (funext h.space) e

end Ricci5.HeatJet
