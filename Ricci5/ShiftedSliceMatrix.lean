import Ricci5.ShiftedSliceInverse
import Ricci5.ShiftedSliceLie

/-! Differentiate the actual raised shape matrix in the unnormalized
normal direction. The two moving index terms form a commutator. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def J (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) :
    CoordinateMatrix d := fun i k => D (fun y => normal (g y) k.succ) i.succ x

def directional (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (F : CoordinateSpace (d+1) → CoordinateMatrix d)
    (x : CoordinateSpace (d+1)) : CoordinateMatrix d :=
  fun i j => advance g (fun y => F y i j) x

def materialMatrix (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (F : CoordinateSpace (d+1) → CoordinateMatrix d)
    (x : CoordinateSpace (d+1)) : CoordinateMatrix d :=
  fun i j => material g F x i j

theorem advance_sum {ι : Type*} [Fintype ι] {F : ι → CoordinateSpace (d+1) → ℝ}
    (a : ∀ k, DifferentiableAt ℝ (F k) x) :
    advance g (fun y => ∑ k, F k y) x = ∑ k, advance g (F k) x := by
  simp only [advance,partial_sum_at a,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem advance_congr {u v : CoordinateSpace (d+1) → ℝ} (a : u =ᶠ[𝓝 x] v) :
    advance g u x=advance g v x := by
  apply Finset.sum_congr rfl
  intro k _
  rw [partial_germ_eq a]

theorem directional_mul {A B : CoordinateSpace (d+1) → CoordinateMatrix d}
    (a : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) :
    directional g (fun y => A y * B y) x =
      directional g A x * B x + A x * directional g B x := by
  ext i j
  simp only [directional,Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  rw [advance_sum (F:=fun k y => A y i k * B y k j) (fun k => (a i k).mul (b k j))]
  exact Finset.sum_congr rfl fun k _ => advance_mul (a i k) (b k j)

theorem material_matrix (F : CoordinateSpace (d+1) → CoordinateMatrix d) :
    materialMatrix g F x=directional g F x + J g x * F x + F x * (J g x)ᵀ := by
  ext i j
  simp only [materialMatrix,directional,J,material,Matrix.mul_apply,Matrix.add_apply,
    Matrix.transpose_apply,mul_comm]

theorem lower_raised (h : RegularAt g x) :
    tangents (g x) * raised g x = S g x := by
  rw [raised,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (tangents_posDef h.at_point).det_pos.ne'),one_mul]

theorem directional_strain (h : RegularAt g x) :
    directional g (S g) x =
      directional g (fun y => tangents (g y)) x * raised g x +
      tangents (g x) * directional g (raised g) x := by
  have a (i j : Fin d) : DifferentiableAt ℝ (fun y => tangents (g y) i j) x :=
    (h.smooth i.succ j.succ).differentiableAt (by norm_num)
  rw [← directional_mul (A:=fun y => tangents (g y)) (B:=raised g) a (raised_diff h)]
  ext i j
  apply advance_congr
  filter_upwards [h.near] with y hy
  rw [lower_raised hy]

theorem material_strain (h : RegularAt g (insertSlice z p)) :
    let x := insertSlice z p
    materialMatrix g (S g) x=square g x + tangents (g x) *
      (directional g (raised g) x + raised g x * (J g x)ᵀ - (J g x)ᵀ * raised g x) := by
  dsimp only
  have e : S g (insertSlice z p) =
      materialMatrix g (fun y => tangents (g y)) (insertSlice z p) := strain_material h
  rw [material_matrix] at e
  rw [material_matrix,directional_strain h,square]
  have r := lower_raised h
  conv_rhs => lhs; lhs; rw [e]
  rw [← r]
  noncomm_ring

end Ricci5.LocalMetric.ShiftedSlice
