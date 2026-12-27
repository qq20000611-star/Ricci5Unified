import Ricci5.SliceNormalSymbols

/-! Differentiate the lower-index identities on a whole germ. No
estimates on a differentiated inverse of the lapse are needed. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

namespace Block
variable (h : Block g N x)
include h

theorem normal_tan_eq (i j : Fin d) :
    Γ g x 0 i.succ j.succ= -strain g x i j/(2*N x^2) := by
  rw [eq_div_iff (by have := h.positive; positivity)]
  linear_combination 2*h.normal_tan i j

theorem normal_mixed_eq (i : Fin (d+1)) : Γ g x 0 0 i=D N i x/N x := by
  rw [eq_div_iff h.positive.ne',mul_comm,h.normal_mixed]

theorem axial_derivative (i j : Fin d) :
    D (fun y => Γ g y 0 i.succ j.succ) 0 x =
      -D (fun y => strain g y i j) 0 x/(2*N x^2) +
        strain g x i j*D N 0 x/N x^3 := by
  have n := h.smooth.differentiableAt (by norm_num)
  have s : DifferentiableAt ℝ (fun y => strain g y i j) x := SpatialJet.partial_differentiable (h.regular.smooth i.succ j.succ) 0
  have a : (fun y => N y*N y*Γ g y 0 i.succ j.succ) =ᶠ[𝓝 x]
      fun y => (-1/2:ℝ)*strain g y i j := by
    filter_upwards [h.near] with y e
    rw [e.normal_tan]; ring
  have b := partial_germ_eq a 0
  rw [partial_mul_at (f:=fun y => N y*N y) (n.mul n) (gamma_diff h.regular _ _ _),partial_mul_at n n,
    partial_mul_at (differentiableAt_const _) s,partialDeriv_const,h.normal_tan_eq] at b
  have nz := h.positive.ne'
  field_simp at b ⊢
  <;> linarith

theorem tangent_derivative (i j : Fin d) :
    D (fun y => Γ g y 0 0 i.succ) j.succ x =
      D (fun y => D N i.succ y) j.succ x/N x -
        D N j.succ x*D N i.succ x/N x^2 := by
  have a : (fun y => N y*Γ g y 0 0 i.succ) =ᶠ[𝓝 x] fun y => D N i.succ y :=
    h.near.mono fun _ e => e.normal_mixed _
  have b := partial_germ_eq a j.succ
  rw [partial_mul_at (h.smooth.differentiableAt (by norm_num)) (gamma_diff h.regular _ _ _),
    h.normal_mixed_eq] at b
  have nz := h.positive.ne'
  field_simp at b ⊢
  <;> linarith

end Block

end Ricci5.LocalMetric.OrthogonalSlice
