import Ricci5.ShiftedSliceMaterial
import Ricci5.ShiftedSliceGauss

/-! Expansion of the non-coordinate curvature contraction directly
from coordinate Riemann. The derivative of ν has to be restored
after passing it under the derivative in the tangential direction. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

theorem along_derivative (h : RegularAt g x) (i j : Fin d) :
    (∑ u, D (fun y => Γ g y 0 u i.succ) j.succ x * normal (g x) u) =
      D (fun y => along g y i.succ 0) j.succ x -
      ∑ k : Fin d, Γ g x 0 i.succ k.succ * D (fun y => normal (g y) k.succ) j.succ x := by
  have swap (u : Fin (d+1)) :
      D (fun y => Γ g y 0 u i.succ) j.succ x=D (fun y => Γ g y 0 i.succ u) j.succ x :=
    partial_germ_eq (h.near.mono fun _ a => gamma_symm a _ _ _) _
  unfold along
  rw [partial_sum_at (f:=fun k y => Γ g y 0 i.succ k * normal (g y) k)
    (fun k => (gamma_diff h 0 i.succ k).mul (normal_diff h k))]
  simp only [partial_mul_at (gamma_diff h _ _ _) (normal_diff h _),Finset.sum_add_distrib,swap]
  have z : (∑ u, Γ g x 0 i.succ u * D (fun y => normal (g y) u) j.succ x) =
      ∑ k : Fin d, Γ g x 0 i.succ k.succ * D (fun y => normal (g y) k.succ) j.succ x := by
    rw [Fin.sum_univ_succ]
    simp only [normal_zero,partialDeriv_const,mul_zero,zero_add]
  rw [z,add_sub_cancel_right]

theorem product_contraction (h : RegularAt g x) (i j : Fin d) :
    (∑ u, (∑ m, (Γ g x m j.succ i.succ * Γ g x 0 u m -
        Γ g x m u i.succ * Γ g x 0 j.succ m)) * normal (g x) u) =
      (fun m => along g x m 0) ⬝ᵥ (fun m => Γ g x m j.succ i.succ) -
        (fun m => Γ g x 0 j.succ m) ⬝ᵥ along g x i.succ := by
  simp only [dotProduct,along,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by
    rw [gamma_symm h 0 u m,gamma_symm h m u i.succ]
    ring

theorem transverse_expansion (h : RegularAt g x) (i j : Fin d) :
    transverse g x i j=
      advance g (fun y => Γ g y 0 j.succ i.succ) x -
        (D (fun y => along g y i.succ 0) j.succ x -
          ∑ k : Fin d, Γ g x 0 i.succ k.succ * D (fun y => normal (g y) k.succ) j.succ x) +
      ((fun m => along g x m 0) ⬝ᵥ (fun m => Γ g x m j.succ i.succ) -
        (fun m => Γ g x 0 j.succ m) ⬝ᵥ along g x i.succ) := by
  rw [← along_derivative h,← product_contraction h,transverse,advance]
  simp only [riemann,add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

end Ricci5.LocalMetric.ShiftedSlice
