import Ricci5.ShiftedSliceCovariant

/-! Normal and tangential covariant derivatives of ν = ∂₀ − β.
They hold for every positive C² metric, with its own lapse. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

theorem d_lower_normal (h : RegularAt g x) (i k : Fin (d+1)) :
    (g x *ᵥ nabla g x i) k + depth g x^2 * Γ g x 0 i k =
      (Pi.single 0 (2*depth g x*D (depth g) i x) : CoordinateSpace (d+1)) k := by
  rw [← lower_derivative h]
  have e : (fun y => (g y *ᵥ normal (g y)) k) =ᶠ[𝓝 x]
      fun y => (Pi.single 0 (depth g y*depth g y) : CoordinateSpace (d+1)) k := by
    filter_upwards [h.positive] with y a
    rw [lower_normal a,depth,sq]
  rw [partial_germ_eq e]
  cases k using Fin.cases with
  | zero =>
    simp only [Pi.single_eq_same,partial_mul_at (depth_diff h) (depth_diff h)]
    ring
  | succ k => simp [Pi.single_apply]

theorem along_zero (h : RegularAt g x) (i : Fin (d+1)) :
    along g x i 0=D (depth g) i x/depth g x := by
  have z := congrArg (fun v : CoordinateSpace (d+1) => v ⬝ᵥ normal (g x))
    (funext (d_lower_normal h i))
  rw [single_dotProduct,normal_zero,mul_one,dotProduct,Finset.sum_congr rfl
    (fun k _ => add_mul ((g x *ᵥ nabla g x i) k) _ (normal (g x) k)),
    Finset.sum_add_distrib,contract_normal h.at_point,nabla_zero] at z
  have e : (∑ k, depth g x^2*Γ g x 0 i k*normal (g x) k)=depth g x^2*along g x i 0 := by
    simp only [along,Finset.mul_sum,mul_assoc]
  rw [e] at z
  have a : 0<depth g x := lapse_pos h.at_point
  rw [eq_div_iff a.ne']
  apply mul_left_cancel₀ a.ne'
  change depth g x ^ 2 * along g x i 0 + _ = _ at z
  linear_combination z/2

theorem tangent_nabla (h : RegularAt g x) (i j : Fin d) :
    (g x *ᵥ nabla g x i.succ) j.succ = -depth g x^2*Γ g x 0 i.succ j.succ := by
  have e := d_lower_normal h i.succ j.succ
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at e
  linarith

/-- This agrees with the strain defined by the material derivative
on every slice. Writing it as a multiple of the second form avoids
coordinates on z-slices when taking one more ambient derivative. -/
def S (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) : CoordinateMatrix d :=
  fun i j => 2*depth g x*secondForm g x i j

theorem S_eq (h : RegularAt g (insertSlice z p)) :
    S g (insertSlice z p)=axialStrain g z p := by
  ext i j
  exact secondForm_strain h i j

theorem S_symm (h : RegularAt g x) (i j : Fin d) : S g x i j=S g x j i := by
  unfold S
  rw [secondForm_symm h i j]

theorem gamma_strain (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (i j : Fin d) :
    S g x i j= -2*depth g x^2*Γ g x 0 i.succ j.succ := by
  have e := congrFun (gamma_vec g x i.succ j.succ) 0
  rw [S,secondForm,normalCoeff,← e,depth,lapse]
  ring

theorem normal_tan (h : RegularAt g x) (i j : Fin d) :
    Γ g x 0 i.succ j.succ = -S g x i j/(2*depth g x^2) := by
  have a : 0<depth g x := lapse_pos h.at_point
  rw [gamma_strain,eq_div_iff (by positivity)]
  ring

end Ricci5.LocalMetric.ShiftedSlice
