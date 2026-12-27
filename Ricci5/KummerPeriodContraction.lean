import Ricci5.EguchiHansonKernelMass

/-! Appendix B3, contraction of the variation with the tensor J in
an orthonormal frame. Two-forms use half the ordered-index sum. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

def pair (A B : Mat4) := tensorPair A B/2
def J (A B : Mat4) := A*Bᵀ
def action (v A : Mat4) := v*A+A*vᵀ

theorem as_trace (A B : Mat4) : tensorPair A B=trace (A*Bᵀ) := by
  simp only [tensorPair,trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem tensor_swap (A B : Mat4) : tensorPair A B=tensorPair B A := by
  simp only [tensorPair,mul_comm]

theorem tensor_transpose (A B : Mat4) : tensorPair Aᵀ Bᵀ=tensorPair A B := by
  simp only [tensorPair,transpose_apply]
  rw [Finset.sum_comm]

theorem tensor_add (A B C : Mat4) :
    tensorPair (A+B) C=tensorPair A C+tensorPair B C := by
  rw [as_trace,Matrix.add_mul,trace_add,←as_trace,←as_trace]

theorem tensor_sub (A B C : Mat4) :
    tensorPair (A-B) C=tensorPair A C-tensorPair B C := by
  rw [as_trace,Matrix.sub_mul,trace_sub,←as_trace,←as_trace]

theorem tensor_neg (A B : Mat4) : tensorPair (-A) B= -tensorPair A B := by
  rw [as_trace,Matrix.neg_mul,trace_neg,←as_trace]

theorem tensor_mul (v A B : Mat4) : tensorPair (v*A) B=tensorPair v (B*Aᵀ) := by
  rw [as_trace,as_trace,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem contraction {A B : Mat4} (a : Aᵀ= -A) (b : Bᵀ= -B) {v : Mat4} (h : vᵀ=v) :
    pair (action v A) B=tensorPair v (J A B) := by
  have e : tensorPair (A*vᵀ) B=tensorPair (v*A) B := by
    rw [←tensor_transpose,transpose_mul,transpose_transpose,a,b,Matrix.mul_neg]
    simp [tensorPair]
  rw [pair,action,tensor_add,e,tensor_mul]
  have z : tensorPair v (B*Aᵀ)=tensorPair v (A*Bᵀ) := by
    rw [← tensor_transpose v (B*Aᵀ),h,transpose_mul,transpose_transpose]
  rw [J,z]
  ring

end Ricci5.PeriodMoments.PeriodForm
