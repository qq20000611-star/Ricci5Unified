import Ricci5.KummerB3Difference

/-! # Cancellation of the connection on contracted slots -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

def twist (c : Five) (A : First D) : First D :=
  fun i => .of fun j k => ∑ l, (c l i * A l j k + c l j * A i l k + c l k * A i j l)

theorem twist_rule (c : Five) (A : First D) (i j k : D) :
    koszul (twist c A) i j k =
      ∑ l, (c l i * koszul A l j k + c l j * koszul A i l k + c l k * koszul A i j l) := by
  simp only [koszul,twist,of_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

def contra (c b : Five) := c*b+b*cᵀ

theorem gamma_twist (b c : Five) (A : First D) (i j k : D) :
    gamma b (twist c A) i j k - gamma (contra c b) A i j k =
      ∑ r, (c r i*gamma b A r j k + c r j*gamma b A i r k - c k r*gamma b A i j r) := by
  simp only [gamma,contra,twist_rule,Matrix.add_apply,mul_apply,transpose_apply,
    ← sub_div,← mul_div_assoc,← add_div,← Finset.sum_div,Finset.mul_sum,Finset.sum_mul,add_mul]
  congr 1
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have q : (∑ l, ∑ r, b k l*c r l*koszul A i j r) =
      ∑ l, ∑ r, b k r*c l r*koszul A i j l := Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add]
  rw [q]
  simp only [← mul_assoc,mul_comm (b k _) (c _ i),mul_comm (b k _) (c _ j)]
  ring

theorem deturck_twist (b c : Five) (A : First D) (j : D) :
    deturck b (twist c A) j - deturck (contra c b) A j =
      ∑ r, c r j*deturck b A r := by
  simp only [deturck,contra,twist_rule,Matrix.add_apply,mul_apply,transpose_apply,
    ← sub_div,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum,Finset.sum_mul,add_mul,
    mul_add,Finset.sum_add_distrib]
  congr 1
  have left : (∑ k, ∑ l, ∑ r, b k l * (c r k * koszul A r l j)) =
      ∑ k, ∑ l, ∑ r, c k r*b r l * koszul A k l j := by
    simp_rw [show ∀ k, (∑ l, ∑ r, b k l * (c r k * koszul A r l j)) =
        ∑ r, ∑ l, b k l * (c r k * koszul A r l j) from fun k => Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have right : (∑ k, ∑ l, ∑ r, b k l * (c r l * koszul A k r j)) =
      ∑ k, ∑ l, ∑ r, b k r*c l r * koszul A k l j := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have last : (∑ k, ∑ l, ∑ r, b k l * (c r j * koszul A k l r)) =
      ∑ r, ∑ k, ∑ l, c r j*(b k l*koszul A k l r) := by
    rw [Finset.sum_comm (f := fun r k => ∑ l, c r j*(b k l*koszul A k l r))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [left,right,last]
  ring

end Ricci5.Kummer.Projection.Tensor.Coordinate
