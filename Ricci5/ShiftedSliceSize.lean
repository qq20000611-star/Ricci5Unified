import Ricci5.ShiftedSliceTrace
import Mathlib.Analysis.Matrix.Order

/-! Verify the doubly raised contraction, including its sign. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

theorem sizeSq_sum (h : RegularAt g x) :
    let A := (tangents (g x))⁻¹
    sizeSq g x =
      ∑ i, ∑ k, ∑ j, ∑ l, A i k * A j l * S g x i j * S g x k l := by
  dsimp only
  simp only [sizeSq,square,raised,trace,diag_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [S_symm h j i,real_metric_symm (tangents_posDef h.at_point).inv l j]
  ring

open scoped MatrixOrder in
theorem sizeSq_nonneg (h : RegularAt g x) : 0 ≤ sizeSq g x := by
  have a := (tangents_posDef h.at_point).inv.posSemidef
  have s : (S g x)ᴴ=S g x := by
    ext i j
    simp [S_symm h j i]
  have b : (square g x).PosSemidef := by
    have w := a.mul_mul_conjTranspose_same (S g x)
    rw [s,Matrix.mul_assoc] at w
    exact w
  obtain ⟨B, e⟩ : ∃ B : CoordinateMatrix d, (tangents (g x))⁻¹=Bᴴ*B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.nonneg
  rw [sizeSq,e,Matrix.mul_assoc,trace_mul_comm]
  exact (b.mul_mul_conjTranspose_same B).trace_nonneg

end Ricci5.LocalMetric.ShiftedSlice
