import Ricci5.KummerScalarFlowShift
import Ricci5.FibreRoughBochner

/-! # Divergence of the rate tensor and the covariant Hessian -/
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

def rateD (g : MetricField) (V : Shift) (x : Space5) (a j : Index5) :=
  adj g (V j) x a - ∑ l, Γ g x l a j • V l x

theorem d_negative (f : Space5 → ℝ) (i : Index5) (x : Space5) :
    ∂₀ (fun y => -f y) i x = -∂₀ f i x := by
  simp only [partialDeriv,fderiv_fun_neg,_root_.neg_apply]

structure Vary (g : MetricField) (V : Shift) (x : Space5) : Prop where
  germ : ∀ᶠ y in 𝓝 x, Variation g V y
  smooth : ∀ j, EntryDiff (V j) x

namespace Vary
variable (r : Vary g V x)
include r

theorem now : Variation g V x := r.germ.self_of_nhds

theorem symm (a j k p : Index5) : rateD g V x a j p k = rateD g V x a k p j := by
  have e : (fun y => V j y p k) =ᶠ[𝓝 x] fun y => V k y p j :=
    r.germ.mono fun _ h => h.symmetry j k p
  have h := r.now
  simp only [rateD,adj,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,connectionMatrix,matD,partial_germ_eq e,h.symmetry j k,
    fun l => h.symmetry l k p,fun l => h.symmetry l j p]
  simp only [mul_comm]
  ring

theorem differential (a k : Index5) :
    trace (matD (V k) a x) = -∂₀ (∂₀ (scalar g) k) a x := by
  have e : (fun y => trace (V k y)) =ᶠ[𝓝 x] fun y => -∂₀ (scalar g) k y :=
    r.germ.mono fun _ h => h.first_trace k
  rw [← d_negative,← partial_germ_eq e]
  exact (partial_sum_at (f:=fun i y => V k y i i) (fun i => r.smooth k i i) a).symm

theorem traceD (a k : Index5) :
    ∑ i, rateD g V x a i i k = -covHess g (scalar g) x a k := by
  simp_rw [fun i => r.symm a i k i]
  change trace (rateD g V x a k) = _
  rw [rateD,adj,trace_sub,trace_sub,trace_add,trace_mul_comm (C₀ g a x),r.differential,
    trace_sum,add_sub_cancel_right,covHess]
  simp only [trace_smul,smul_eq_mul,r.now.first_trace,mul_neg,Finset.sum_neg_distrib]
  ring

end Vary

end Ricci5.ScalarFlow
