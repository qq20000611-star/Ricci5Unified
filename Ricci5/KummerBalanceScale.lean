import Ricci5.KummerBalanceForm

/-! # Products and sums of formal parameter slots -/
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
  {I : Type*} [Fintype I] (a : Frame V Ix) (A : Square) (b : Sharp V) (l : Dual W)

def total (f : I → Data V W) : Data V W := ⟨∑ i, (f i).x,∑ i, (f i).d,∑ i, (f i).dd,∑ i, (f i).t⟩

def neg (u : Data V W) : Data V W := ⟨-u.x,-u.d,-u.dd,-u.t⟩

def scale (u : Data V W) (v : Data V ℝ) : Data V W where
  x := v.x • u.x
  d := slot i => v.x • u.d i + v.d i • u.x
  dd := slot2 i j => v.x • u.dd i j + v.d i • u.d j + v.d j • u.d i + v.dd i j • u.x
  t := v.x • u.t + v.t • u.x

omit [FiniteDimensional ℝ V] in
theorem take_total (f : I → Data V W) :
    (total f).take a A b l = ∑ i, (f i).take a A b l := by
  apply HeatJet.Jet.ext
  · simp [take,total]
  · ext; simp [take,total]
  simp only [take,total,map_sum,sum_apply,HeatJet.Jet.sum_op,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

omit [FiniteDimensional ℝ V] in
theorem take_neg (u : Data V W) : u.neg.take a A b l = - u.take a A b l := by
  apply HeatJet.Jet.ext
  · simp [take,neg]
  · ext; simp [take,neg]
  simp only [take,neg,map_neg,neg_apply,HeatJet.Jet.neg_op,Finset.sum_neg_distrib]
  ring

theorem take_scale (u : Data V W) (v : Data V ℝ) (h : A = co a b) :
    (scale u v).take a A b l = u.take a A b l * v.take a A b test := by
  apply HeatJet.Jet.ext
  · simp [take,scale,test,mul_comm]
  · ext; simp [take,scale,test,mul_comm,add_comm]
  have c : HeatJet.pairing A (u.take a A b l).d (v.take a A b test).d = _ :=
    (congrArg (fun t => HeatJet.pairing t (u.take a A b l).d (v.take a A b test).d) h).trans
      (mixed a b (l.comp u.d) v.d)
  rw [HeatJet.Jet.mul_op,c]
  simp only [take,test,scale,bundle2_apply,map_add,map_smul,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,Finset.sum_add_distrib,
    ←Finset.mul_sum,mul_comm]
  ring

end Data

end Ricci5.Balance
