import Ricci5.ShiftedSliceBianchi

/-! Transfer trace and divergence to the actual strain of a marked
metric. The path speeds are constant in the fibre directions. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric)
variable {V : GaugeFamily d m} {K : TensorFamily d m}

variable {M : MetricFamily d m}
variable {F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1)}
  {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
  {dt : CoordinateMatrix (d+1)} {s : Set ℝ}

theorem trace_path (M : MetricFamily d m) (K : TensorFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m) (u : CoordinateSpace 2)
    (a : Fin 2) (q : CoordinateSpace d) :
    fibreTrace (M (P u)) (pathTensor K P u a) q =
      ∑ A, speed P u a A * fibreTrace (M (P u)) (K A (P u)) q := by
  rw [fibreTrace,path_tensor_matrix,Finset.mul_sum]
  simp only [mul_smul_comm,trace_sum,trace_smul,smul_eq_mul,fibreTrace]

theorem nabla_path
    (r : ∀ A i j, DifferentiableAt ℝ (fun y => K A (P u) y i j) q)
    (g : CoordinateSpace d → CoordinateMatrix d) (a : Fin 2) (i j k : Fin d) :
    nablaTensor g (pathTensor K P u a) q i j k =
      ∑ A, nablaTensor g (K A (P u)) q i j k * speed P u a A := by
  have term (v : Fin d → ℝ) (w : Fin m → Fin d → ℝ) :
      ∑ l, v l * (∑ A, w A l * speed P u a A) =
        ∑ A, (∑ l, v l * w A l)*speed P u a A := by
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [nablaTensor,path_tensor_d r]
  simp only [pathTensor,nablaTensor,sub_mul,Finset.sum_sub_distrib]
  rw [term (fun l => christoffel g q l i j) (fun A l => K A (P u) q l k),
    term (fun l => christoffel g q l i k) (fun A l => K A (P u) q j l)]

theorem div_path
    (r : ∀ A i j, DifferentiableAt ℝ (fun y => K A (P u) y i j) q)
    (g : CoordinateSpace d → CoordinateMatrix d) (a : Fin 2) (j : Fin d) :
    fibreDiv g (pathTensor K P u a) q j =
      ∑ A, fibreDiv g (K A (P u)) q j * speed P u a A := by
  simp only [fibreDiv,nabla_path r,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem Marked.trace (H : Marked F M V P u q) :
    Matrix.trace (raised (F (u 1)) (insertSlice (u 0) q)) =
      ∑ A, speed P u 0 A * fibreTrace (M (P u)) (modes M V A (P u)) q := by
  have b : tangents (F (u 1) (insertSlice (u 0) q))=M (P u) q := H.point.metric
  rw [raised,H.strain,b]
  exact trace_path M (modes M V) P u 0 q

theorem Marked.div (H : Marked F M V P u q)
    (r : ∀ A i j, DifferentiableAt ℝ (fun y => modes M V A (P u) y i j) q) (j : Fin d) :
    divS (F (u 1)) (u 0) q j =
      ∑ A, fibreDiv (M (P u)) (modes M V A (P u)) q j * speed P u 0 A := by
  have t : (fun y => S (F (u 1)) (insertSlice (u 0) y)) =ᶠ[𝓝 q]
      pathTensor (modes M V) P u 0 := H.fibre.mono fun _ w => w.strain
  exact (div_germ H.slice t j).trans (div_path r (M (P u)) 0 j)

theorem Marked.ricci (H : Marked F M V P u q) (i j : Fin d) :
    OrthogonalSlice.fibreRicci (induced (F (u 1)) (u 0)) q i j =
      OrthogonalSlice.fibreRicci (M (P u)) q i j :=
  fibreRicci_germ H.slice i j

end Ricci5.LocalMetric.ShiftedSlice
