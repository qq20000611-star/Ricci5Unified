import Ricci5.ShiftedSliceTensor

/-! Exact expansion of the fibre defect into the linear heat term
and a quadratic expression in axial first derivatives. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric)
variable {V : GaugeFamily d m} {K : TensorFamily d m}

def heat (P : CoordinateSpace 2 → CoordinateSpace m) (u : CoordinateSpace 2)
    (A : Fin m) := speed P u 1 A - D (fun y => speed P y 0 A) 0 u

def axialQuadratic (V : GaugeFamily d m) (K : TensorFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m) (u : CoordinateSpace 2)
    (q : CoordinateSpace d) (H : CoordinateMatrix d) (i j : Fin d) :=
  ∑ A, ∑ B, (lieMetric (K A (P u)) (V B (P u)) q i j -
    D (fun p => K A p q i j) B (P u) + (K A (P u) q * (H * K B (P u) q)) i j) *
      speed P u 0 A * speed P u 0 B

theorem path_tensor_axial (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (a : ∀ A i j, DifferentiableAt ℝ (fun p => K A p q i j) (P u)) (i j : Fin d) :
    pathTensor K P u 1 q i j - D (fun y => pathTensor K P y 0 q i j) 0 u =
      (∑ A, K A (P u) q i j * heat P u A) -
        ∑ A, ∑ B, D (fun p => K A p q i j) B (P u) * speed P u 0 A * speed P u 0 B := by
  have b := lift_derivative (V:=fun A p x => K A p x i) h j (fun A => a A i j) 0 0
  change pathTensor K P u 1 q i j - D (fun y =>
    pathLift (fun A p x => K A p x i) P y 0 q j) 0 u = _
  rw [b,pathTensor,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [heat,Finset.sum_mul]
  have z : (∑ B, speed P u 0 B * D (fun p => K A p q i j) B (P u) * speed P u 0 A) =
      ∑ B, D (fun p => K A p q i j) B (P u)*speed P u 0 A*speed P u 0 B :=
    Finset.sum_congr rfl fun B _ => by ring
  rw [z]
  ring

theorem path_tensor_defect (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (a : ∀ A i j, DifferentiableAt ℝ (fun p => K A p q i j) (P u))
    (s : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (r : ∀ A i j, DifferentiableAt ℝ (fun y => K A (P u) y i j) q)
    (H : CoordinateMatrix d) (i j : Fin d) :
    pathTensor K P u 1 q i j -
      (D (fun y => pathTensor K P y 0 q i j) 0 u -
       lieMetric (pathTensor K P u 0) (pathLift V P u 0) q i j) +
      (pathTensor K P u 0 q * (H * pathTensor K P u 0 q)) i j =
      (∑ A, K A (P u) q i j * heat P u A) + axialQuadratic V K P u q H i j := by
  have expand (a b c : ℝ) : a-(b-c) = a-b+c := by ring
  rw [expand,path_tensor_axial h a,
    path_tensor_lie s r,path_tensor_square]
  simp only [axialQuadratic,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end Ricci5.LocalMetric.ShiftedSlice
