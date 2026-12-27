import Ricci5.ShiftedSliceProjection
import Ricci5.SliceTangentialCurvature

/-! Tangential and transverse contributions to Ricci in the ORIGINAL
chart. The normal entry need not be a coordinate vector. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def tangentTerm (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (k i j : Fin d) :=
  horizontal (g x) (fun l => riemann g x l i.succ k.succ j.succ) k

def transverse (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (i j : Fin d) :=
  ∑ u, riemann g x 0 i.succ u j.succ*normal (g x) u

theorem split_trace (i j : Fin d) :
    OrthogonalSlice.fibreRicci g x i.succ j.succ =
      transverse g x i j + ∑ k, tangentTerm g x k i j := by
  simp only [OrthogonalSlice.fibreRicci,transverse,Fin.sum_univ_succ,tangentTerm,
    horizontal,normal_zero,normal_succ,mul_one,mul_neg,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,mul_comm]
  ring

theorem recover_riemann {f : CoordinateSpace d → CoordinateMatrix d}
    (h : RegularAt f p) (i j k : Fin d) :
    ∑ l, (f p)⁻¹ k l * lowered f p l i k j = riemann f p k i k j := by
  change ((f p)⁻¹ *ᵥ (f p *ᵥ fun a => riemann f p a i k j)) k=_
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h.at_point.det_pos.ne'),one_mulVec]

theorem second_mul (h : RegularAt g x) (u v i j : Fin d) :
    secondForm g x u v * secondForm g x i j =
      S g x u v * S g x i j / (4*depth g x^2) := by
  have r : 0<depth g x := lapse_pos h.at_point
  rw [eq_div_iff (by positivity)]
  unfold S
  ring

theorem tangent_term (h : RegularAt g (insertSlice z p)) (k i j : Fin d) :
    let x := insertSlice z p
    tangentTerm g x k i j=riemann (induced g z) p k i k j +
      (S g x i k*raised g x k j-S g x i j*raised g x k k)/(4*depth g x^2) := by
  let x := insertSlice z p
  let A := (tangents (g x))⁻¹
  have e (l : Fin d) :
      lowered g x l.succ i.succ k.succ j.succ =
      lowered (induced g z) p l i k j +
      (S g x i k*S g x j l-S g x i j*S g x k l)/(4*depth g x^2) := by
    have a := gauss_lowered h l i k j
    rw [second_mul h,second_mul h,S_symm h j i,S_symm h k i] at a
    unfold x
    rw [a]
    ring
  have a : tangentTerm g x k i j = ∑ l, A k l * lowered g x l.succ i.succ k.succ j.succ := by
    rw [tangentTerm,horizontal_inverse h.at_point]
    rfl
  have b : (∑ l, A k l * lowered (induced g z) p l i k j)=riemann (induced g z) p k i k j :=
    recover_riemann h.induced i j k
  change tangentTerm g x k i j=riemann (induced g z) p k i k j + _
  rw [a,← b,raised_S h,raised_S h]
  simp only [e,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  unfold A x
  ring

theorem tangent_sum (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    (∑ k, tangentTerm g x k i j)=OrthogonalSlice.fibreRicci (induced g z) p i j +
      (square g x i j-S g x i j*trace (raised g x))/(4*depth g x^2) := by
  dsimp only
  simp only [tangent_term h,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_sub_distrib,← Finset.mul_sum,OrthogonalSlice.fibreRicci,square,
    Matrix.mul_apply,trace,diag_apply]

end Ricci5.LocalMetric.ShiftedSlice
