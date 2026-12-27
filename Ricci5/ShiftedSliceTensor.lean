import Ricci5.ShiftedSlicePathBracket
import Ricci5.ShiftedSliceLine

/-! Algebra of the horizontal perturbation in the parameter modes. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric)
abbrev TensorFamily (d m : ℕ) :=
  Fin m → CoordinateSpace m → CoordinateSpace d → CoordinateMatrix d

def pathTensor (K : TensorFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (a : Fin 2) (q : CoordinateSpace d) : CoordinateMatrix d :=
  fun i j => ∑ A, K A (P u) q i j * speed P u a A

variable {V : GaugeFamily d m} {K : TensorFamily d m}

theorem path_tensor_d (r : ∀ A i j, DifferentiableAt ℝ (fun y => K A (P u) y i j) q)
    (a : Fin 2) (l i j : Fin d) :
    D (fun y => pathTensor K P u a y i j) l q =
      ∑ A, D (fun y => K A (P u) y i j) l q * speed P u a A :=
  path_fibre (V:=fun A p x => K A p x i) (fun A j => r A i j) a l j

theorem path_tensor_matrix (K : TensorFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (a : Fin 2) (q : CoordinateSpace d) :
    pathTensor K P u a q=∑ A, speed P u a A • K A (P u) q := by
  ext i j
  simp only [pathTensor,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem path_tensor_square (K : TensorFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) (H : CoordinateMatrix d)
    (i j : Fin d) :
    (pathTensor K P u 0 q * (H * pathTensor K P u 0 q)) i j =
      ∑ A, ∑ B, (K A (P u) q * (H * K B (P u) q)) i j * speed P u 0 A * speed P u 0 B := by
  rw [path_tensor_matrix,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

theorem two_sums (a b w : Fin m → ℝ) :
    (∑ B, b B*w B)*(∑ A, a A*w A)=∑ A, ∑ B, b B*a A*w A*w B := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun B _ => by ring

theorem path_tensor_lie (s : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (r : ∀ A i j, DifferentiableAt ℝ (fun y => K A (P u) y i j) q) (i j : Fin d) :
    lieMetric (pathTensor K P u 0) (pathLift V P u 0) q i j =
      ∑ A, ∑ B, lieMetric (K A (P u)) (V B (P u)) q i j *
        speed P u 0 A * speed P u 0 B := by
  simp only [lieMetric,path_tensor_d r,path_fibre s]
  simp only [pathLift,pathTensor,two_sums]
  simp only [← Finset.sum_add_distrib]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  exact Finset.sum_congr rfl fun k _ => by ring

end Ricci5.LocalMetric.ShiftedSlice
