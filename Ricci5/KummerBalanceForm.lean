import Ricci5.KummerBalanceEvaluate
import Ricci5.KummerB4Evolution

/-! # A metric evaluated on two moving vectors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g f : Jet V} {b d : Sharp V} {dt : Form V} {A : Square}
  {a : Frame V Ix} {B : Ix → Ix → HeatJet.Jet A} {p q : Row} {i j k : Ix} {w : V} {D : V → V}

namespace Data
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (a : Frame V Ix) (A : Square) (b : Sharp V) (u : Data V (Lin V W))
  (v : Data V V) (l : Dual W)

def test := (ContinuousLinearMap.id ℝ ℝ)

theorem take_form (g : Jet V) (dt : Form V) (x y : Data V V) (h : A = co a b) :
    (((field g dt).apply x).apply y).take a A b test =
      form (chart a A g dt b) (fun i => x.take a A b (a.l i)) (fun j => y.take a A b (a.l j)) := by
  rw [evaluate _ _ _ _ _ _ h]
  simp_rw [evaluate a A b (field g dt) x _ h,Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

def line (L : LinearJet V) (R : Lin V V) (x : V) : Data V V where
  x := L.A x
  d := L.B.flip x
  dd := slot2 i j => L.C i j x
  t := R x

def time (L : LinearJet V) (R : Lin V V) (g : Jet V) (dt : Form V) : Form V :=
  slot2 x y => dt (L.A x) (L.A y) + g.val (R x) (L.A y) + g.val (L.A x) (R y)

theorem act (L : LinearJet V) (R : Lin V V) (g : Jet V) (dt : Form V) (x y : V) :
    (((field g dt).apply (line L R x)).apply (line L R y)).take a A b test =
      cov a A (L.act g) (time L R g dt) b x y := by
  apply HeatJet.Jet.ext
  · rfl
  · ext i; rfl
  simp only [apply,line,time,take,field,test,cov,flatLap,LinearJet.act_dd,ContinuousLinearMap.id_apply,
    bundle2_apply,bundle_apply,add_apply,ContinuousLinearMap.flip_apply,Finset.sum_add_distrib]
  ring

end Data

end Ricci5.Balance
