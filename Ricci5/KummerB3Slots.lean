import Ricci5.KummerB3ProductRate

/-! # Contraction of a connection difference into the two covariant slots -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

def slots (E : Conn D) (v : Five) : First D :=
  fun i => .of fun j k => ∑ l, (E i j l * v l k + E i k l * v j l)

def twoSlots (c v : Five) : Five :=
  .of fun i j => ∑ l, (c l i * v l j + c l j * v i l)

def rotated (c : Five) (E : Conn D) : Conn D :=
  fun i j k => ∑ l, (c l i * E l j k + c l j * E i l k - c k l * E i j l)

theorem slots_add (E F : Conn D) (v w : Five) :
    slots (E+F) v = slots E v + slots F v ∧ slots E (v+w) = slots E v + slots E w := by
  constructor <;> funext i <;> ext j l <;>
    simp only [slots,of_apply,Pi.add_apply,Matrix.add_apply,← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun k _ => by ring

theorem slots_twist (E : Conn D) (v c : Five) :
    slots (rotated c E) v + slots E (twoSlots c v) = twist c (slots E v) := by
  funext i
  ext j k
  simp only [slots,twoSlots,rotated,twist,of_apply,Pi.add_apply,Matrix.add_apply,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  have a : (∑ l, ∑ r, c l r * E i j r * v l k) = ∑ l, ∑ r, c r l * E i j l * v r k :=
    Finset.sum_comm
  have b : (∑ l, ∑ r, c l r * E i k r * v j l) = ∑ l, ∑ r, c r l * E i k l * v j r :=
    Finset.sum_comm
  symm
  rw [Finset.sum_comm]
  rw [← sub_eq_zero]
  apply Eq.trans _ (show (∑ l, ∑ r, c l r * E i j r * v l k) -
      (∑ l, ∑ r, c r l * E i j l * v r k) +
      ((∑ l, ∑ r, c l r * E i k r * v j l) - ∑ l, ∑ r, c r l * E i k l * v j r) = 0
        from by rw [a,b]; ring)
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem twist_sub (c : Five) (A B : First D) :
    twist c (A-B) = twist c A - twist c B := by
  funext i
  ext j k
  simp only [twist,of_apply,Pi.sub_apply,Matrix.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.Projection.Tensor.Coordinate
