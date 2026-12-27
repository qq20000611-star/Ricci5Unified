import Ricci5.KummerHeatGaugeInverse
import Ricci5.SliceHorizontalResidual

/-! # Recovering the two differential-of-drift terms in the Lie derivative -/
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

open OrthogonalSlice

def linearW (g : Space5 → MetricMatrix) (x : Space5) (i j : Index5) :=
  ∑ k, ∂₀ (fun y => W g y k) i x * g x k j

theorem linearW_quad (g : Space5 → MetricMatrix) (x v : Space5) :
    quad v (linearW g x) = dW g x (g x *ᵥ v) v := by
  simp only [quad,linearW,dW,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem drift_quad (h : RegularAt g x) (v : Space5) :
    quad v (fun i j => drift g (fun y => g y i j) x) = -drift g (dualSq g (g x *ᵥ v)) x := by
  simp only [drift,dual_d h (p:=g x *ᵥ v) rfl,mul_neg,Finset.sum_neg_distrib,neg_neg]
  simp only [quad,Finset.mul_sum]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem lie_quad (h : RegularAt g x) (v : Space5) :
    quad v (lieMetric g (W g) x) =
      -drift g (dualSq g (g x *ᵥ v)) x + 2 * dW g x (g x *ᵥ v) v := by
  have a : lieMetric g (W g) x = ((fun i j => drift g (fun y => g y i j) x) +
      linearW g x) + (fun i j => linearW g x j i) := by
    funext i j
    simp only [lieMetric,Pi.add_apply,drift,linearW,Finset.sum_add_distrib,
      fun k => real_metric_symm h.at_point i k]
  have b : quad v (fun i j => linearW g x j i) = quad v (linearW g x) := by
    rw [quad,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (v j)]
  rw [a,quad_add,b,quad_add,drift_quad h,linearW_quad]
  ring

end Ricci5.HeatGauge
