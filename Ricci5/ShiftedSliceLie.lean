import Ricci5.ShiftedSliceMaterial
import Ricci5.SliceHorizontalResidual

/-! Identify the two tensor-index terms in the material derivative
with precisely the Lie derivative along the actual shift. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

open OrthogonalSlice (lieMetric tangential)

theorem normal_succ_d (h : RegularAt g (insertSlice z p)) (i k : Fin d) :
    D (fun y => normal (g y) k.succ) i.succ (insertSlice z p) =
      -D (fun y => restrictedShift g z y k) i p := by
  rw [← partial_slice (z:=z) (p:=p) (normal_diff h k.succ)]
  change D (fun q => -restrictedShift g z q k) i p=_
  simp only [partialDeriv,fderiv_fun_neg,ContinuousLinearMap.neg_apply]

theorem material_eq (h : RegularAt g (insertSlice z p))
    {F : CoordinateSpace (d+1) → CoordinateMatrix d}
    (a : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (insertSlice z p)) (i j : Fin d) :
    material g F (insertSlice z p) i j =
      D (fun y => F y i j) 0 (insertSlice z p) -
        lieMetric (fun y => F (insertSlice z y)) (restrictedShift g z) p i j := by
  simp only [material,advance_eq,normal_succ_d h,lieMetric,partial_slice (a i j),
    neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  unfold restrictedShift
  ring

theorem strain_material (h : RegularAt g (insertSlice z p)) :
    S g (insertSlice z p) = fun i j =>
      material g (fun y => tangents (g y)) (insertSlice z p) i j := by
  have e (i j : Fin d) : DifferentiableAt ℝ (fun y => tangents (g y) i j) (insertSlice z p) :=
    (h.smooth i.succ j.succ).differentiableAt (by norm_num)
  ext i j
  rw [S_eq h,material_eq h e,axialStrain,lieShift,lieMetric]
  simp only [induced,tangents,Matrix.submatrix_apply,mul_comm]

def projected (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (V : CoordinateSpace (d+1) → CoordinateSpace (d+1)) (z : ℝ)
    (q : CoordinateSpace d) := horizontal (g (insertSlice z q)) (V (insertSlice z q))

theorem projected_d (h : RegularAt g (insertSlice z p))
    {V : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
    (a : ∀ i, DifferentiableAt ℝ (fun y => V y i) (insertSlice z p)) (i k : Fin d) :
    D (fun q => projected g V z q k) i p =
      D (fun y => V y k.succ) i.succ (insertSlice z p) +
      (D (fun y => restrictedShift g z y k) i p *V (insertSlice z p) 0+
        restrictedShift g z p k * D (fun y => V y 0) i.succ (insertSlice z p)) := by
  have b (u) : DifferentiableAt ℝ (fun q => V (insertSlice z q) u) p :=
    (a u).comp p ((insertSlice_smooth z).differentiable (by norm_num) p)
  have add {f q : CoordinateSpace d → ℝ} (df : DifferentiableAt ℝ f p)
      (dq : DifferentiableAt ℝ q p) : D (fun y => f y+q y) i p=D f i p+D q i p := by
    simp only [partialDeriv,fderiv_fun_add df dq,ContinuousLinearMap.add_apply]
  change D (fun q => V (insertSlice z q) k.succ + restrictedShift g z q k*V (insertSlice z q) 0) i p=_
  rw [add (q:=fun q => restrictedShift g z q k*V (insertSlice z q) 0)
    (b k.succ) ((shift_diff h k).mul (b 0)),partial_mul_at (shift_diff h k) (b 0),
    partial_slice (a _),partial_slice (a _)]

end Ricci5.LocalMetric.ShiftedSlice
