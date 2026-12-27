import Ricci5.ShiftedSliceProjection

/-! The drift derivatives along ν = ∂₀ − β. The derivative of the
covariant strain has two additional index terms. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def advance (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (f : CoordinateSpace (d+1) → ℝ) (x : CoordinateSpace (d+1)) :=
  ∑ u, D f u x * normal (g x) u

def material (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (F : CoordinateSpace (d+1) → CoordinateMatrix d) (x : CoordinateSpace (d+1))
    (i j : Fin d) :=
  advance g (fun y => F y i j) x +
    (∑ k : Fin d, D (fun y => normal (g y) k.succ) i.succ x * F x k j) +
    ∑ k : Fin d, D (fun y => normal (g y) k.succ) j.succ x * F x i k

theorem advance_eq (f : CoordinateSpace (d+1) → ℝ) :
    advance g f x = D f 0 x - ∑ k : Fin d, sliceShift (g x) k * D f k.succ x := by
  rw [advance,Fin.sum_univ_succ,normal_zero,mul_one,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [normal_succ,mul_neg,mul_comm]

theorem advance_mul {f a : CoordinateSpace (d+1) → ℝ}
    (b : DifferentiableAt ℝ f x) (c : DifferentiableAt ℝ a x) :
    advance g (fun y => f y*a y) x=advance g f x*a x+f x*advance g a x := by
  simp only [advance,partial_mul_at b c,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem connection_along_diff (h : RegularAt g x) (i l : Fin (d+1)) :
    DifferentiableAt ℝ (fun y => along g y i l) x :=
  DifferentiableAt.fun_sum fun k _ => (gamma_diff h l i k).mul (normal_diff h k)

theorem strain_diff (h : RegularAt g x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => S g y i j) x := by
  simp_rw [gamma_strain]
  exact (((depth_diff h).pow 2).const_mul _).mul (gamma_diff h _ _ _)

theorem adv_symbol (h : RegularAt g x) (i j : Fin d) :
    advance g (fun y => Γ g y 0 j.succ i.succ) x =
      -advance g (fun y => S g y i j) x/(2*depth g x^2) +
        S g x i j*advance g (depth g) x/depth g x^3 := by
  have n := depth_diff h
  have e : (fun y => depth g y*depth g y*Γ g y 0 j.succ i.succ) =ᶠ[𝓝 x]
      (fun y => (-1/2:ℝ)*S g y i j) := by
    filter_upwards [h.near] with y a
    rw [S_symm a i j,gamma_strain]
    ring
  have u : advance g (fun y => depth g y*depth g y*Γ g y 0 j.succ i.succ) x =
      advance g (fun y => (-1/2:ℝ)*S g y i j) x :=
    Finset.sum_congr rfl fun k _ => by rw [partial_germ_eq e]
  have z : advance g (fun _ => (-1/2:ℝ)) x=0 := by simp [advance]
  rw [advance_mul (f:=fun y => depth g y*depth g y) (n.mul n) (gamma_diff h _ _ _),
    advance_mul n n,advance_mul (differentiableAt_const _) (strain_diff h i j),z,
    normal_tan h,S_symm h j i] at u
  have nz : 0<depth g x := lapse_pos h.at_point
  field_simp at u ⊢
  <;> linarith

theorem along_transverse_d (h : RegularAt g x) (i j : Fin d) :
    D (fun y => along g y i.succ 0) j.succ x =
      D (fun y => D (depth g) i.succ y) j.succ x/depth g x -
        D (depth g) j.succ x*D (depth g) i.succ x/depth g x^2 := by
  have a : (fun y => depth g y*along g y i.succ 0) =ᶠ[𝓝 x] fun y => D (depth g) i.succ y := by
    filter_upwards [h.near] with y b
    rw [along_zero b,mul_div_cancel₀ _ (show depth g y ≠ 0 from (lapse_pos b.at_point).ne')]
  have b := partial_germ_eq a j.succ
  rw [partial_mul_at (depth_diff h) (connection_along_diff h _ _),along_zero h] at b
  have nz : 0<depth g x := lapse_pos h.at_point
  field_simp at b ⊢
  <;> linarith

end Ricci5.LocalMetric.ShiftedSlice
