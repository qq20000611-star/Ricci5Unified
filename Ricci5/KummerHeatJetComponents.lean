import Ricci5.KummerHeatJetRing

/-! # Component maps and evaluation of finite scalar expressions -/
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

namespace Jet

def valHom (a : Square) : Jet a →+* ℝ where
  toFun := Jet.v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_zero' := rfl

def dxHom (a : Square) (i : Ix) : Jet a →+ ℝ where
  toFun x := x.d i
  map_add' _ _ := rfl
  map_zero' := rfl

def opHom (a : Square) : Jet a →+ ℝ where
  toFun x := x.op
  map_add' _ _ := rfl
  map_zero' := rfl

variable {I : Type*} (l : Finset I) (f : I → Jet a)

@[simp] theorem sum_v : (∑ i ∈ l, f i).v = ∑ i ∈ l, (f i).v :=
  map_sum (valHom a) f l

@[simp] theorem sum_d (j : Ix) : (∑ i ∈ l, f i).d j = ∑ i ∈ l, (f i).d j :=
  map_sum (dxHom a j) f l

@[simp] theorem sum_op : (∑ i ∈ l, f i).op = ∑ i ∈ l, (f i).op :=
  map_sum (opHom a) f l

@[simp] theorem mul_d_apply (x y : Jet a) (i : Ix) :
    (x*y).d i = x.d i * y.v + x.v * y.d i := by simp [mul_d,mul_comm]

def act (w : Row) (x : Jet a) := x.op - ∑ i, w i * x.d i

theorem act_sum (w : Row) : act w (∑ i ∈ l, f i) = ∑ i ∈ l, act w (f i) := by
  simp only [act,sum_op,sum_d,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=l)]

theorem act_mul (w : Row) (x y : Jet a) :
    act w (x*y) = x.v*act w y + act w x*y.v - pairing a x.d y.d := by
  have r i : w i * (x*y).d i = (w i * x.d i)*y.v+x.v*(w i*y.d i) := by
    rw [mul_d_apply]; ring
  simp only [act,mul_op,r,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
  ring

end Jet

end Ricci5.HeatJet
