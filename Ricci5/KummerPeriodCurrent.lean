import Ricci5.KummerPeriodGreen

/-! Bianchi contribution to the Green current for twice the Ricci
variation. The current has a value and a first covariant derivative
in the same frame as the two jets. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

namespace NormalData

def bianchi (H : NormalData) (j : Fin 4) :=
  ∑ k, (H.d k k j-H.d j k k/2)

def divergence (Z : NormalData) (j : Fin 4) := ∑ k, Z.d k k j

def current (H Z : NormalData) (i : Fin 4) :=
  H.green Z i + 2*∑ j, Z.val i j*H.bianchi j

def dCurrent (H Z : NormalData) : Mat4 := fun i k =>
  H.dGreen Z i k + 2*∑ j, (Z.d i k j*H.bianchi j + Z.val k j*dBianchi H.dd i j)

theorem lie_pair {Z : Mat4} (s : Zᵀ=Z) (D : Mat4) :
    tensorPair (lie D) Z = 2*tensorPair Z D := by
  have e : tensorPair Dᵀ Z=tensorPair D Z := by
    rw [← tensor_transpose,transpose_transpose,s]
  rw [lie,tensor_add,e,tensor_swap D,two_mul]

theorem product_div (H Z : NormalData) (d : Z.divergence=0) :
    (∑ i, ∑ j, Z.d i i j*H.bianchi j)=0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← Finset.sum_mul,show (∑ i, Z.d i i j)=0 from congrFun d j,zero_mul]

theorem current_trace (H Z : NormalData) (d : Z.divergence=0) :
    trace (H.dCurrent Z)=trace (H.dGreen Z)+2*tensorPair Z.val (dBianchi H.dd) := by
  simp only [dCurrent,trace,diag_apply,Finset.sum_add_distrib,← Finset.mul_sum,tensorPair]
  rw [H.product_div Z d,zero_add]

theorem paired_ricci {R : Curv} (r : FlatRicci R) (H Z : NormalData)
    (c : covariant R H.val H.dd) (h : H.valᵀ=H.val) (a : ∀ i j, (H.dd i j)ᵀ=H.dd i j)
    (s : Z.valᵀ=Z.val) (d : Z.divergence=0) (k : Z.operator R=0) :
    tensorPair (twiceRicci H.dd) Z.val=trace (H.dCurrent Z) := by
  rw [ricci_variation r c h a,tensor_add,lie_pair s,current_trace H Z d,green_trace r,k]
  have z : tensorPair H.val 0=0 := by simp [tensorPair]
  rw [z,sub_zero]
  rfl

end NormalData

end Ricci5.PeriodMoments.PeriodForm
