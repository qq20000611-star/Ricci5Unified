import Ricci5.KummerScalarFlowSkew
import Ricci5.FibreTraceDerivative

/-! # First contraction and differentiation under the Ricci trace -/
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
theorem left (g : MetricField) (x : Space5) (a j k : Index5) :
    ∑ i, (C₀ g a x * R₀ g i j x) i k = ∑ i, side g x a i j i k := by
  simp only [side,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    connectionMatrix]
  rw [Finset.sum_comm]

omit r in
theorem right (g : MetricField) (x : Space5) (a j k : Index5) :
    ∑ i, (R₀ g i j x * C₀ g a x) i k =
      ∑ l, Γ g x l a k * ricciMatrix g x l j := by
  simp only [ricciMatrix,ricci,Matrix.mul_apply,Finset.mul_sum,connectionMatrix,curvatureMatrix]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit r in
theorem last (g : MetricField) (x : Space5) (a j k : Index5) :
    ∑ i, side g x a j i i k = -∑ l, Γ g x l a j * ricciMatrix g x k l := by
  simp only [side,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ricciMatrix,ricci,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [r_skew g x l i,Matrix.neg_apply,mul_neg]
    rfl

theorem contract (a j k : Index5) :
    ∑ i, full g x a i j i k = nablaTensor g (ricciMatrix g) x a k j := by
  have d : ∂₀ (fun y => ricciMatrix g y k j) a x = ∑ i, matD (R₀ g i j) a x i k :=
    partial_sum_at (f := fun i y => R₀ g i j y i k) (fun i => r.curv i j i k) a
  simp only [full,adj,Matrix.sub_apply,Matrix.add_apply,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,left,right,last,nablaTensor,d]
  ring

theorem first (a j k : Index5) :
    nablaTensor g (ricciMatrix g) x a k j - nablaTensor g (ricciMatrix g) x j k a =
      ∑ i, full g x i a j i k := by
  rw [← r.contract,← r.contract,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := r.bianchi a i j
  rw [r.flip i j a,r.flip j a i] at h
  have u := congrArg (fun m : MetricMatrix => m i k) h
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.zero_apply] at u
  linarith

end Strong

end Ricci5.ScalarFlow
