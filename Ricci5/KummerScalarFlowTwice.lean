import Ricci5.KummerScalarFlowFirst
import Ricci5.KummerB2RicciSymmetry

/-! # The contracted differential Bianchi identity in a five-dimensional chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

namespace Strong
variable (r : Strong g x)
include r

omit r in
theorem ric_symm (u : RegularAt g x) : (ricciMatrix g x)ᵀ = ricciMatrix g x :=
  Matrix.ext fun i j => Kummer.AxialGauge.Axis.ricci_symm u j i

omit r in
theorem scalar_trace (u : RegularAt g x) : scalar g x = fibreTrace g (ricciMatrix g) x := by
  change trace ((g x)⁻¹ * (ricciMatrix g x)ᵀ) = _
  rw [ric_symm u]
  rfl

theorem exchange (a i j : Index5) :
    ∑ k, (g x)⁻¹ j k * full g x i a j i k =
    ∑ l, (g x)⁻¹ i l * full g x i j a j l := by
  have h := congrArg (fun m : MetricMatrix => m i j) (r.raised i a j)
  conv at h => rhs; rw [r.flip i a j,transpose_neg,Matrix.mul_neg,neg_neg]
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [real_metric_symm r.at_point.inv j k,mul_comm]

theorem second (a : Index5) :
    ∑ j, ∑ k, (g x)⁻¹ j k * ∑ i, full g x i a j i k =
    ∑ i, ∑ l, (g x)⁻¹ i l * nablaTensor g (ricciMatrix g) x i l a := by
  simp only [Finset.mul_sum,← r.contract]
  conv_lhs =>
    arg 2; ext j; rw [Finset.sum_comm]
    arg 2; ext i; rw [r.exchange a i j]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ds (a : Index5) : ∂₀ (scalar g) a x =
    ∑ k, ∑ j, (g x)⁻¹ k j * nablaTensor g (ricciMatrix g) x a k j := by
  have h : scalar g =ᶠ[𝓝 x] fibreTrace g (ricciMatrix g) :=
    r.near.mono fun _ u => scalar_trace u
  rw [partial_germ_eq h,trace_d r.toRegularAt r.ric]

theorem contracted (a : Index5) : ∂₀ (scalar g) a x =
    2 * ∑ i, ∑ k, (g x)⁻¹ i k * nablaTensor g (ricciMatrix g) x i k a := by
  have e := r.second a
  simp only [← r.first,mul_sub,Finset.sum_sub_distrib] at e
  rw [r.ds,Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j; arg 2; ext k
    rw [real_metric_symm r.at_point.inv k j]
  linarith only [e]

end Strong

end Ricci5.ScalarFlow
