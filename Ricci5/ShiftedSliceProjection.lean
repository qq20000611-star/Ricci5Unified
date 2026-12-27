import Ricci5.ShiftedSliceTransport

/-! Projection of an ambient vector along the actual normal.
The mixed connection includes the full derivative of the shift. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def raised (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) :=
  (tangents (g x))⁻¹ * S g x

def square (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) :=
  S g x * raised g x

theorem raised_S (h : RegularAt g x) (i k : Fin d) :
    raised g x k i=∑ a, (tangents (g x))⁻¹ k a*S g x i a := by
  rw [raised,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [S_symm h a i]

theorem square_commutes (h : RegularAt g x) (i j : Fin d) :
    square g x i j=square g x j i := by
  have e (a b : Fin d) : square g x a b=dualPair (tangents (g x))
      (fun k => S g x a k) (fun k => S g x b k) := by
    simp only [square,Matrix.mul_apply,raised_S h,dualPair,dotProduct,Matrix.mulVec]
  rw [e,e,dualPair_symm (tangents_posDef h.at_point)]

theorem horizontal_inverse {G : CoordinateMatrix (d+1)} (h : G.PosDef)
    (v : CoordinateSpace (d+1)) :
    horizontal G v=(tangents G)⁻¹ *ᵥ tailCov (G *ᵥ v) := by
  have e : tailCov (G *ᵥ v)=tangents G *ᵥ horizontal G v :=
    funext (horizontal_lower h v)
  rw [e,mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (tangents_posDef h).det_pos.ne'),one_mulVec]

theorem horizontal_symbol (h : RegularAt g (insertSlice z p)) (i j k : Fin d) :
    let x := insertSlice z p
    horizontal (g x) (fun l => Γ g x l i.succ j.succ) k=Γ (induced g z) p k i j := by
  dsimp only
  have e : tailCov (g (insertSlice z p) *ᵥ
      (fun l => Γ g (insertSlice z p) l i.succ j.succ)) =
      (fun a => firstKind (induced g z) p a i j) := by
    funext a
    exact (lower_gamma h.at_point a.succ i.succ j.succ).trans (firstKind_induced h a i j).symm
  rw [horizontal_inverse h.at_point,e]
  exact (congrFun (gamma_vec (induced g z) p i j) k).symm

theorem horizontal_nabla (h : RegularAt g x) (i k : Fin d) :
    horizontal (g x) (nabla g x i.succ) k=raised g x k i/2 := by
  rw [horizontal_inverse h.at_point,Matrix.mulVec,dotProduct,raised_S h,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [tailCov,tangent_nabla h,gamma_strain]
  ring

theorem horizontal_along (h : RegularAt g x) (i k : Fin d) :
    horizontal (g x) (along g x i.succ) k=raised g x k i/2 -
      D (fun y => normal (g y) k.succ) i.succ x := by
  rw [← horizontal_nabla h,horizontal,horizontal,nabla_zero,nabla]
  ring

end Ricci5.LocalMetric.ShiftedSlice
