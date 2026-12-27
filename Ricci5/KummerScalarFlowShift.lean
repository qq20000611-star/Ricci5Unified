import Ricci5.KummerScalarFlowTwice

/-! # The two traces of the connection rate on a Ricci solution -/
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

abbrev Shift := Index5 → MetricField
variable {V : Shift}

structure Variation (g : MetricField) (V : Shift) (x : Space5) : Prop extends Strong g x where
  symmetry : ∀ a j p, V a x p j = V j x p a
  compat : ∀ a k j, -2 * nablaTensor g (ricciMatrix g) x a k j =
    (g x * V a x) j k + (g x * V a x) k j

def contractedRate (g : MetricField) (V : Shift) (x : Space5) (p : Index5) :=
  ∑ a, ∑ k, (g x)⁻¹ a k * V a x p k

namespace Variation
variable (r : Variation g V x)
include r

theorem cancel (a : Index5) :
    ∑ k, ∑ j, (g x)⁻¹ k j * (g x * V a x) j k = trace (V a x) := by
  change trace ((g x)⁻¹ * (g x * V a x)) = _
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ r.at_point.det_pos.ne'.isUnit,one_mul]

theorem other (a : Index5) :
    ∑ k, ∑ j, (g x)⁻¹ k j * (g x * V a x) k j = trace (V a x) := by
  rw [Finset.sum_comm,← r.cancel]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [real_metric_symm r.at_point.inv k j]

theorem first_trace (a : Index5) : trace (V a x) = -∂₀ (scalar g) a x := by
  have h : -2 * ∂₀ (scalar g) a x = trace (V a x) + trace (V a x) := by
    rw [r.ds]
    have e (a b : ℝ) : -2 * (a*b) = a * (-2*b) := by ring
    simp only [Finset.mul_sum,e,r.compat,mul_add,Finset.sum_add_distrib,r.cancel,r.other]
  linarith only [h]

omit r in
theorem first_term (g : MetricField) (V : Shift) (x : Space5) (j : Index5) :
    ∑ a, ∑ k, (g x)⁻¹ a k * (g x * V a x) j k =
    (g x *ᵥ contractedRate g V x) j := by
  simp only [contractedRate,Matrix.mulVec,dotProduct,Matrix.mul_apply,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem second_term (j : Index5) :
    ∑ a, ∑ k, (g x)⁻¹ a k * (g x * V a x) k j = trace (V j x) := by
  rw [← r.cancel]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by
    simp only [Matrix.mul_apply,r.symmetry a j]

theorem second_trace : contractedRate g V x = 0 := by
  have d : g x *ᵥ contractedRate g V x = 0 := by
    ext j
    have h := r.contracted j
    have e (a b : ℝ) : -(2 * (a*b)) = a * (-2*b) := by ring
    have f := congrArg Neg.neg h
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib,e,r.compat,mul_add,Finset.sum_add_distrib,
      first_term,r.second_term,r.first_trace] at f
    change _ = (0:ℝ)
    linarith only [f]
  have u := congrArg (fun v => (g x)⁻¹ *ᵥ v) d
  simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ r.at_point.det_pos.ne'.isUnit,
    Matrix.one_mulVec,Matrix.mulVec_zero] using u

end Variation

end Ricci5.ScalarFlow
