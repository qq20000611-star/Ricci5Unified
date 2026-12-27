import Ricci5.ShiftedSliceMaterial
import Ricci5.SliceLapseHessian

/-! Both connection products in the transverse curvature,
split into normal and projected tangential parts. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

theorem first_product (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    (fun m => along g x m 0) ⬝ᵥ (fun m => Γ g x m j.succ i.succ) =
      -S g x i j * advance g (depth g) x / (2*depth g x^3) +
        (∑ k : Fin d, Γ (induced g z) p k j i * D (depth g) k.succ x)/depth g x := by
  dsimp only
  rw [resolve (g (insertSlice z p))]
  have e : (fun m => along g (insertSlice z p) m 0) ⬝ᵥ normal (g (insertSlice z p)) =
      advance g (depth g) (insertSlice z p)/depth g (insertSlice z p) := by
    unfold dotProduct advance
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [along_zero h]; ring
  rw [e,normal_tan h,S_symm h j i]
  congr 1
  · ring
  · rw [dotProduct,Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by
      rw [tailCov,along_zero h,horizontal_symbol h]
      ring

def shear (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (i j : Fin d) :=
  ∑ k : Fin d, D (fun y => normal (g y) k.succ) i.succ x * S g x j k

theorem second_product (h : RegularAt g x) (i j : Fin d) :
    (fun m => Γ g x 0 j.succ m) ⬝ᵥ along g x i.succ =
      D (depth g) j.succ x*D (depth g) i.succ x/depth g x^2 +
        (-square g x i j/(4*depth g x^2)+shear g x i j/(2*depth g x^2)) := by
  rw [resolve (g x)]
  have e : (fun m => Γ g x 0 j.succ m) ⬝ᵥ normal (g x)=along g x j.succ 0 := rfl
  rw [e,along_zero h,along_zero h,square_commutes h]
  congr 1
  · ring
  · rw [dotProduct,square,Matrix.mul_apply,shear,← Finset.sum_neg_distrib,Finset.sum_div,
      Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [tailCov,normal_tan h,horizontal_along h]
      ring

theorem index_term (h : RegularAt g x) (i j : Fin d) :
    (∑ k : Fin d, Γ g x 0 i.succ k.succ * D (fun y => normal (g y) k.succ) j.succ x) =
      -shear g x j i/(2*depth g x^2) := by
  rw [shear,← Finset.sum_neg_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by rw [normal_tan h]; ring

theorem transport_strain (h : RegularAt g x) (i j : Fin d) :
    material g (S g) x i j=
      advance g (fun y => S g y i j) x+shear g x i j+shear g x j i := by
  rw [material,shear,shear]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by rw [S_symm h k j]

theorem fibre_hessian (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    OrthogonalSlice.hessian (induced g z) (fun y => depth g (insertSlice z y)) p i j =
      D (fun y => D (depth g) i.succ y) j.succ x -
        ∑ k : Fin d, Γ (induced g z) p k j i*D (depth g) k.succ x := by
  have e : (fun y => D (fun q => depth g (insertSlice z q)) i y)=ᶠ[𝓝 p]
      fun y => D (depth g) i.succ (insertSlice z y) := by
    filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually h.near] with y a
    exact partial_slice (depth_diff a) i
  dsimp only
  rw [OrthogonalSlice.hessian,partial_germ_eq e]
  have a : DifferentiableAt ℝ (fun y => D (depth g) i.succ y) (insertSlice z p) := by
    apply ((depth_diff h).mul (connection_along_diff h i.succ 0)).congr_of_eventuallyEq
    filter_upwards [h.near] with y b
    change _=depth g y*along g y i.succ 0
    rw [along_zero b,mul_div_cancel₀ _ (show depth g y ≠ 0 from (lapse_pos b.at_point).ne')]
  rw [partial_slice a]
  simp only [partial_slice (depth_diff h)]

end Ricci5.LocalMetric.ShiftedSlice
