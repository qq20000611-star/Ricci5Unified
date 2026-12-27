import Ricci5.KummerScalarFlowAdj

/-! # The trace of the Ricci variation equals the scalar Laplacian -/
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

variable {V : Shift}

open LocalMetric.ShiftedSlice.Bochner

def row (V : Shift) (p : Index5) (x : Space5) : MetricMatrix := fun j k => V j x p k

def rateRic (g : MetricField) (V : Shift) (x : Space5) : MetricMatrix :=
  fun k j => ∑ i, (rateD g V x i j - rateD g V x j i) i k

namespace Vary
variable (r : Vary g V x)
include r

theorem zero (p : Index5) : fibreTrace g (row V p) x = 0 := by
  have h : (row V p x)ᵀ = row V p x := Matrix.ext fun i j => r.now.symmetry j i p
  rw [fibreTrace,← h]
  exact congrFun r.now.second_trace p

theorem trace_nabla (a p : Index5) :
    ∑ j, ∑ k, (g x)⁻¹ j k * nablaTensor g (row V p) x a j k = 0 := by
  have h : fibreTrace g (row V p) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [r.germ] with y u
    have v : (row V p y)ᵀ = row V p y := Matrix.ext fun i j => u.symmetry j i p
    rw [fibreTrace,← v]
    exact congrFun u.second_trace p
  rw [← trace_d r.now.toRegularAt (T:=row V p) (fun i j => r.smooth i p j),
    partial_germ_eq h,partialDeriv_const]

theorem correction (a p : Index5) :
    ∑ j, ∑ k, (g x)⁻¹ j k * (C₀ g a x * V j x) p k = 0 := by
  have e : (C₀ g a x *ᵥ contractedRate g V x) p = 0 := by
    rw [r.now.second_trace,Matrix.mulVec_zero]; rfl
  rw [← e]
  simp only [contractedRate,Matrix.mulVec,dotProduct,Matrix.mul_apply,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem vanish (a p : Index5) :
    ∑ j, ∑ k, (g x)⁻¹ j k * rateD g V x a j p k = 0 := by
  have h (j k) : rateD g V x a j p k =
      nablaTensor g (row V p) x a j k + (C₀ g a x * V j x) p k := by
    simp only [rateD,adj,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,
      connectionMatrix,Matrix.smul_apply,smul_eq_mul,nablaTensor,row,matD,mul_comm]
    ring
  simp only [h,mul_add,Finset.sum_add_distrib,r.trace_nabla,r.correction,add_zero]

theorem lap :
    trace ((g x)⁻¹ * (rateRic g V x)ᵀ) = scalarLap g (scalar g) x := by
  change ∑ k, ∑ j, (g x)⁻¹ k j * rateRic g V x k j = _
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext j; arg 2; ext k
    rw [real_metric_symm r.now.at_point.inv k j]
  simp only [rateRic,Matrix.sub_apply,Finset.sum_sub_distrib,r.traceD,
    sub_neg_eq_add,mul_add,Finset.sum_add_distrib,scalarLap]
  rw [add_eq_right]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => r.vanish i i

end Vary

end Ricci5.ScalarFlow
