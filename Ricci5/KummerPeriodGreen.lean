import Ricci5.KummerHarmonicAction

/-! Green identity for the two-tensor operator on a Ricci-flat
background. The curvature contraction is self-adjoint pointwise.
Only first and second normal covariant derivatives enter the
divergence of the Green vector field. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

theorem curvature_adjoint {R : Curv} (r : FlatRicci R) (H Z : Mat4) :
    tensorPair (curvature R H) Z=tensorPair H (curvature R Z) := by
  have q (i k j l) : R i k j l=R k i l j := by
    rw [r.skew k i j l,r.sym k i j l,r.skew l j k i,r.sym l j k i,neg_neg]
  simp only [tensorPair,curvature,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [q i k j l]; ring

theorem tensor_sum (Q : Fin 4 → Mat4) (Z : Mat4) :
    tensorPair (∑ i, Q i) Z=∑ i, tensorPair (Q i) Z := by
  simp only [Fin.sum_univ_four,tensor_add]

theorem lap_pair (R : Curv) (H Z : Mat4) (Q : Fin 4 → Mat4) :
    tensorPair (lap R H Q) Z= -(∑ i, tensorPair (Q i) Z)-2*tensorPair (curvature R H) Z := by
  rw [lap,two_smul,tensor_sub,tensor_neg,tensor_sum,tensor_add,two_mul]

structure NormalData where
  val : Mat4
  d : Fin 4 → Mat4
  dd : Curv

namespace NormalData

def operator (H : NormalData) (R : Curv) := lap R H.val fun i => H.dd i i

def green (H Z : NormalData) (i : Fin 4) :=
  tensorPair H.val (Z.d i) - tensorPair (H.d i) Z.val

def dGreen (H Z : NormalData) : Mat4 := fun i j =>
  (tensorPair (H.d i) (Z.d j)+tensorPair H.val (Z.dd i j)) -
    (tensorPair (H.dd i j) Z.val + tensorPair (H.d j) (Z.d i))

theorem green_trace {R : Curv} (r : FlatRicci R) (H Z : NormalData) :
    trace (H.dGreen Z) =
      tensorPair (H.operator R) Z.val - tensorPair H.val (Z.operator R) := by
  rw [operator,operator,lap_pair,tensor_swap H.val,lap_pair,curvature_adjoint r,
    tensor_swap H.val (curvature R Z.val)]
  have e (i) : dGreen H Z i i=tensorPair (Z.dd i i) H.val-tensorPair (H.dd i i) Z.val := by
    rw [dGreen,tensor_swap H.val]
    ring
  simp only [trace,diag_apply,e,Finset.sum_sub_distrib]
  ring

end NormalData

end Ricci5.PeriodMoments.PeriodForm
