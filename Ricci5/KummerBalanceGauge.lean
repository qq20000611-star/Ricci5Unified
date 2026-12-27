import Ricci5.KummerBalanceSlots

/-! # Separating a reference connection from the Euclidean heat gauge -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

def traceConn (a : Frame V ι) (b : Sharp V) (f : Jet V) (d : Sharp V) :=
  a.trace b (christ d f.d)

def traceRate (a : Frame V ι) (g : Jet V) (b : Sharp V) (f : Jet V) (d : Sharp V) (x : V) :=
  a.trace b (dc d f x) + a.trace (derivInv b (g.d x)) (christ d f.d)

def reduced (a : Frame V ι) (g : Jet V) (b : Sharp V) (x y : V) :=
  2 * ricci a g b x y - lie g (traceConn a b g b) (traceRate a g b g b) x y

theorem change (g f : Jet V) (b d : Sharp V) (dt : Form V) (v : V) (D : V → V) :
    residual a 1 f d g b dt v D x y =
      dt x y + reduced a g b x y -
        lie g (v - traceConn a b f d) (D - traceRate a g b f d) x y := by
  have h : vector a f d g b = traceConn a b g b - traceConn a b f d := by
    simp only [vector,traceConn,Frame.trace,sub_apply,Finset.sum_sub_distrib]
  have l : vectorD a f d g b = traceRate a g b g b - traceRate a g b f d := by
    funext w
    simp only [vectorD,traceRate,Pi.sub_apply,Frame.trace,sub_apply,Finset.sum_sub_distrib]
    abel
  simp only [Kummer.Residual.residual,modified,reduced,h,l,lie,map_sub,sub_apply,Pi.sub_apply]
  ring

def term (g : Jet V) (b : Sharp V) (x y e u : V) :=
  2 * g.val (riem g b x y e) u - g.d (christ b g.d e u) x y -
    g.val (dc b g x e u + christ b g.d e (derivInv b (g.d x) (g.val u))) y -
    g.val x (dc b g y e u + christ b g.d e (derivInv b (g.d y) (g.val u)))

include m
theorem contracted :
    reduced a g b x y = ∑ i, term g b x y (a.e i) (b (a.l i)) := by
  simp only [reduced,traceConn,traceRate,lie,ricci,Frame.trace,Frame.tr,term,m.tr_term,m.right,
    map_sum,map_add,sum_apply,add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  ring

end Ricci5.Balance
