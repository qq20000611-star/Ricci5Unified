import Ricci5.KummerHeatGaugeChrist

/-! # The heat reaction is the negative squared covariant gradient -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.HeatGauge

open LocalMetric LocalMetric.ShiftedSlice
open LocalMetric.ShiftedSlice.Bochner
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
variable {g : Space5 → MetricMatrix} {x : Space5} {p v : Space5} {i j k : Index5}

open Kummer.AxisHeat Parametrix HeatJet Ricci5.Bochner
local notation "N" => Ricci5.Bochner.inner
variable {a : Square}

theorem push_A (h : RegularAt g x) : push (dual (A g x)) (A g x) = A g x := by
  have u : invertible (A g x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr h.at_point.inv.det_pos.ne'.isUnit
  have e : mat (push (dual (A g x)) (A g x)) = mat (A g x) := by
    rw [mat_push,mat_sym (sym_A h),inv_ok u,one_mul]
  exact congrArg (fun M : Mat => fun i j => M i j) e

theorem forcing_eq (h : RegularAt g x) (i j : Index5) :
    forcing (A g x) (gradA g x) i j = -(2 * N (A g x) (C g x i) (C g x j)) := by
  rw [forcing,koszul_eq h,koszul_eq h,inner_frame,push_A h]

def Hess (g : Space5 → MetricMatrix) (x p : Space5) : Square := fun i j => H g p x i j

theorem inner_expansion (g : Space5 → MetricMatrix) (x p : Space5) (D : Square) :
    N a (Hess g x p) D = ∑ l, N a (C g x l) D * p l := by
  have e i j : Hess g x p i j = ∑ l, C g x l i j * p l := by
    simp [Hess,C,H_eq,coord,Pi.single_apply]
  simp only [Ricci5.Bochner.inner,tracePair,e,Finset.sum_mul]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem square_eq (h : RegularAt g x) (p : Space5) :
    gradSquare (g x)⁻¹ (H g p x) = N (A g x) (Hess g x p) (Hess g x p) := by
  rw [gradSquare_trace,mat_inner,mat_sym (sym_A h)]
  change trace ((g x)⁻¹ * (H g p x * (g x)⁻¹ * (H g p x)ᴴ)) =
    trace ((H g p x)ᵀ * ((g x)⁻¹ * H g p x * (g x)⁻¹))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [←Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem reaction (h : RegularAt g x) (p : Space5) :
    contract (of (forcing (A g x) (gradA g x))) p p = -(2 * gradSquare (g x)⁻¹ (H g p x)) := by
  rw [square_eq h,inner_expansion]
  have e i : N (A g x) (C g x i) (Hess g x p) =
      ∑ j, N (A g x) (C g x i) (C g x j) * p j := by
    rw [inner_comm (sym_A h),inner_expansion]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_comm (sym_A h)]
  simp only [contract,of_apply,forcing_eq h,e,Finset.mul_sum,Finset.sum_mul,
    ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.HeatGauge
