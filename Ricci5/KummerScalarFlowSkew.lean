import Ricci5.KummerScalarFlowBianchi

/-! # Metric skew symmetry for the full curvature derivative -/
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

theorem flip (a i j : Index5) : full g x a i j = -full g x a j i := by
  simp only [full,adj,r.derivative,r_skew g x i j,Matrix.mul_neg,Matrix.neg_mul]
  abel

omit r in
theorem skew (h : RegularAt g x) (i j : Index5) :
    g x * R₀ g i j x + (R₀ g i j x)ᵀ * g x = 0 := by
  ext p q
  have e : (g x)ᵀ = g x := Matrix.ext fun u v => real_metric_symm h.at_point v u
  have d : (R₀ g i j x)ᵀ * g x = (g x * R₀ g i j x)ᵀ := by rw [transpose_mul,e]
  rw [d]
  change lowered g x p q i j + lowered g x q p i j = 0
  rw [lowered_skew_first h p q,neg_add_cancel]

theorem adj_metric (a i j : Index5) :
    g x * adj g (R₀ g i j) x a + (adj g (R₀ g i j) x a)ᵀ * g x = 0 := by
  have w := g_diff r.toRegularAt
  have v := r.curv i j
  have h : (fun y => g y * R₀ g i j y + (R₀ g i j y)ᵀ * g y) =ᶠ[𝓝 x] fun _ => 0 :=
    r.near.mono fun _ t => skew t i j
  have b := matD_congr h a
  have z : matD (fun _ => 0) a x = 0 := Matrix.ext fun _ _ => partialDeriv_const 0 a x
  rw [z,matD_add (w.mul v) (v.transpose.mul w),matD_mul w v,matD_mul v.transpose w,
    matD_transpose,metricMatrix_derivative r.toRegularAt] at b
  have c := skew r.toRegularAt i j
  simp only [adj,transpose_sub,transpose_add,transpose_mul]
  linear_combination (norm := noncomm_ring) b - (C₀ g a x)ᵀ * c - c * C₀ g a x

theorem side_metric (a i j : Index5) :
    g x * side g x a i j + (side g x a i j)ᵀ * g x = 0 := by
  simp only [side,Matrix.mul_sum,transpose_sum,Matrix.sum_mul,transpose_smul,
    Matrix.mul_smul,Matrix.smul_mul,← Finset.sum_add_distrib,← smul_add,
    skew r.toRegularAt,smul_zero,Finset.sum_const_zero]

theorem full_metric (a i j : Index5) :
    g x * full g x a i j + (full g x a i j)ᵀ * g x = 0 := by
  simp only [full,transpose_sub,transpose_add]
  linear_combination (norm := noncomm_ring) r.adj_metric a i j - r.side_metric a i j +
    r.side_metric a j i

theorem raised (a i j : Index5) :
    full g x a i j * (g x)⁻¹ = -((g x)⁻¹ * (full g x a i j)ᵀ) := by
  have w := congrArg (fun M => (g x)⁻¹ * M * (g x)⁻¹) (r.full_metric a i j)
  have u := r.at_point.det_pos.ne'.isUnit
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul,
    ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul] at w
  rw [Matrix.mul_assoc _ (g x),Matrix.mul_nonsing_inv _ u,mul_one] at w
  exact eq_neg_of_add_eq_zero_left w

end Strong

end Ricci5.ScalarFlow
