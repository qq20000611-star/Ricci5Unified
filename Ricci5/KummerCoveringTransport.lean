import Ricci5.KummerCoveringBill
import Ricci5.KummerWeldTransform

/-! # Coordinate invariance of the scalar cost -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {b v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}

structure Healthy (G : State) : Prop where
  act : G.g.Metric G.B
  ref : G.f.Metric G.D

theorem healthy {Q : Input C2} (m : Q.Valid h) : Healthy (Weld.realize Q h) :=
  ⟨Q.shift.coord_metric m.shear m.total,Q.shift.coord_metric m.shear m.metric⟩

structure Follows (d e : Balance.Data Room ℝ) (c : Change Room) : Prop where
  time : d.t = e.t
  first : ∀ x, d.d x = e.d (c.J x)
  second : ∀ x y, d.dd x y = e.dd (c.J x) (c.J y) + e.d (c.K x y)

open Balance (traceConn)
variable (a : G.Carries N c) (g : Healthy G) (n : Healthy N)
include a g n

theorem transform :
    c.J (traceConn frame G.B G.f G.D) = traceConn frame N.B N.f N.D + frame.trace G.B c.K := by
  unfold traceConn
  rw [frame.independent (c.moved frame) N.B]
  simp only [Residual.Frame.trace,map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a.reference.christoffel n.ref g.ref,a.actual.inverse n.act g.act]
  rfl

theorem pushed : c.J G.speed + frame.trace G.B c.K = N.speed := by
  rw [State.speed,State.speed,map_sub,a.field,transform a g n]
  abel

theorem contraction (f : Follows d e c) :
    frame.trace G.B d.dd = frame.trace N.B e.dd + e.d (frame.trace G.B c.K) := by
  rw [frame.independent (c.moved frame) N.B]
  simp only [Residual.Frame.trace,map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f.second,a.actual.inverse n.act g.act]
  rfl

theorem transport (f : Follows d e c) : cost G d = cost N e := by
  rw [cost,cost,f.time,f.first,contraction a g n f,←pushed a g n,map_add]
  ring

end Ricci5.Covering
