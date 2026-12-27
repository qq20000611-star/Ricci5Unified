import Ricci5.KummerHeatGaugeTrace

/-! # The scalar Laplacian in the heat-coordinate drift -/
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

def lap (g : Space5 → MetricMatrix) (f : Space5 → ℝ) (x : Space5) :=
  ∑ i, ∑ k, (g x)⁻¹ i k * ∂₀ (∂₀ f k) i x

def drift (g : Space5 → MetricMatrix) (f : Space5 → ℝ) (x : Space5) :=
  ∑ i, W g x i * ∂₀ f i x

theorem drift_lap (h : RegularAt g x) (f : Space5 → ℝ) :
    scalarLap g f x = lap g f x - drift g f x := by
  simp only [scalarLap,covHess,mul_sub,Finset.sum_sub_distrib,lap]
  congr 1
  simp only [drift,W,Finset.mul_sum,Finset.sum_mul]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => by rw [fibre_symbol_symm h l i k,mul_assoc]

def dualSq (g : Space5 → MetricMatrix) (p : Space5) : Space5 → ℝ :=
  fun y => contract (g y)⁻¹ p p

def dW (g : Space5 → MetricMatrix) (x p v : Space5) :=
  ∑ j, (∑ l, p l * ∂₀ (fun y => W g y l) j x) * v j

theorem scalar (h : RegularAt g x) (p : Space5) (hv : (g x)⁻¹ *ᵥ p = v) :
    lap g (dualSq g p) x - 2 * gradSquare (g x)⁻¹ (H g p x) - drift g (dualSq g p) x =
      2 * (contract (ricci g x) v v - dW g x p v) := by
  have b := bochner_eq (b:=fun _ => p) h (fun _ => contDiffAt_const)
  rw [drift_lap h,contract_dot,hv] at b
  have e : roughOne g (fun _ => p) x ⬝ᵥ v = contract (ricci g x) v v - dW g x p v := by
    simp only [dotProduct,rough_eq h,hv,sub_mul,Finset.sum_sub_distrib,dW]
    congr 1
    simp only [contract,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at b
  change lap g (dualSq g p) x - drift g (dualSq g p) x =
    2 * (_ + gradSquare _ (H g p x)) at b
  linarith

end Ricci5.HeatGauge
