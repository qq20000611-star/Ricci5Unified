import Ricci5.EguchiHansonNormalTensor

/-! The two identifications used to pass from the fibre Hilbert space
to the three form components preserve the indicated inner products. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}

theorem contract_trace (A B : Mat4) : contract A B=Matrix.trace (Aᵀ*B) := by
  simp only [contract,colDot,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]

theorem entries_inner (A B : Columns) : contract (entries A) (entries B)=⟪A,B⟫ := by
  rw [PiLp.inner_apply,contract]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k, ⟪A i,frame k⟫*⟪B i,frame k⟫)=⟪A i,B i⟫
  simp [Fin.sum_univ_four,frame,Quaternion.inner_def,Quaternion.re_mul,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  <;> ring

theorem adapted_inner (ψ : ℝ) (A B : Columns) :
    contract (adaptedEntries ψ A) (adaptedEntries ψ B)=⟪A,B⟫ := by
  rw [←entries_inner,adaptedEntries,adaptedEntries,contract_trace,contract_trace,transition_symm,
    Matrix.transpose_mul,Matrix.transpose_mul,transition_symm]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc (transition ψ) (transition ψ) _,transition_square,
    Matrix.one_mul]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc,transition_square,Matrix.mul_one]

set_option maxHeartbeats 3000000 in
theorem orthogonal_axes {A B : Mat4} (p : LeftForm A) (h : LeftForm B) (i j : Fin 3) :
    contract (rightQuaternion (tensorAxis i)*A) (rightQuaternion (tensorAxis j)*B)=
      if i=j then contract A B else 0 := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := h
  fin_cases i <;> fin_cases j <;>
    simp (config:={decide:=true}) [contract,colDot,Fin.sum_univ_four,Fin.ext_iff,
      Matrix.mul_apply,rightQuaternion,tensorAxis,signedAxis,quaternionMatrix,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem contract_flip (A B : Mat4) : contract A B=contract B A := by
  simp only [contract,colDot,mul_comm]

theorem axes_sum {A B : Fin 3 → Mat4} (p : ∀ i, LeftForm (A i)) (h : ∀ i, LeftForm (B i)) :
    contract (∑ i,rightQuaternion (tensorAxis i)*A i)
      (∑ j,rightQuaternion (tensorAxis j)*B j)=∑ i,contract (A i) (B i) := by
  rw [contract_flip,contract_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [contract_flip,contract_sum]
  simp_rw [fun j => orthogonal_axes (p i) (h j) i j]
  simp

end Ricci5.EguchiHanson.Link
