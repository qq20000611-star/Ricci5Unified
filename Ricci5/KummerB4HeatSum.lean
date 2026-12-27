import Ricci5.KummerB4HeatRegular
import Ricci5.KummerB4HeatTail
import Ricci5.KummerB4TensorSource

/-! # The B4 tensor sum and an additional tail feed the A2 source space -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
namespace Slabs
variable {a : Slabs Ξ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}
variable {Q R : a.Domain → Form V} {w : Ξ → ℝ}

def square (a : Slabs Ξ) (ξ : Ξ) := a.ε ξ ^ 2

/-- Both constants are chosen simultaneously for every datum in the
    family and every unit component functional on the tensor space. -/
def Source (a : Slabs Ξ) (w : Ξ → ℝ) (F : a.Domain → Form V) :=
  ∃ C : ℝ, 0 < C ∧ ∀ ξ (l : Form V →L[ℝ] ℝ), ‖l‖ ≤ 1 →
    SumSpace a.L a.collar a.T a.α (a.α+a.β) (C*a.square ξ)
      (C*(a.square ξ + w ξ)) (a.component l F ξ)

theorem tensor_source (sum : (a.grid φ).TensorSum Q) (rough : a.Regions φ w R)
    (p : ∀ ξ, 0 ≤ w ξ) : a.Source w (Q+R) := by
  obtain ⟨A,h,d,r⟩ := sum
  obtain ⟨B,hB,g⟩ := regular_input h d
  have q : a.Regions φ a.square (Q-A) := r
  have k := q.add rough
  let C := max B (H.cost k)
  refine ⟨C,hB.trans_le (le_max_left _ _),?_⟩
  intro ξ l u
  obtain ⟨G,f⟩ := g ξ l u
  have v (j) : 0 ≤ (a.square+w) j := add_nonneg (sq_nonneg _) (p j)
  have t := k.tail v u ξ
  refine ⟨_,_,G,f.enlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    t.enlarge (mul_le_mul_of_nonneg_right (le_max_right _ _) (v ξ)),a.component_period _ _ _,?_⟩
  intro z _
  change l (A (a.point ξ z)) + l ((Q-A+R) (a.point ξ z)) = l ((Q+R) (a.point ξ z))
  simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  abel

theorem tensor_quadratic (sum : (a.grid φ).TensorSum Q) :
    a.Source (fun _ => 0) Q := by
  have h : a.Regions φ (fun _ => 0) (0 : a.Domain → Form V) :=
    H.zero _ fun i => by simp [weights]
  simpa only [add_zero] using tensor_source sum h (fun _ => le_rfl)

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
