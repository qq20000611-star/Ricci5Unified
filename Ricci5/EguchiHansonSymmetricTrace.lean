import Ricci5.EguchiHansonTraceFreeJet

/-! The quaternionic subspace used by the operator is exactly the
ordinary trace-free symmetric block in the orthonormal frame. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}

set_option maxHeartbeats 2600000 in
theorem traceFree_block {A : Mat4} (s : Aᵀ=A) (t : Matrix.trace A=0) : inTensorBlock A := by
  refine ⟨fun i => component i A,fun _ => ⟨_,rfl⟩,?_⟩
  have e (i j : Fin 4) : A j i=A i j := congrArg (fun P : Mat4 => P i j) s
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_four] at t
  funext k l
  fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_three,component,projectVector,tensorAxis,signedAxis,rightQuaternion,
      quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
      e 0 1,e 0 2,e 0 3,e 1 2,e 1 3,e 2 3] <;> linarith only [t]

set_option maxHeartbeats 3000000 in
theorem symmetric_block {A : Mat4} (h : inTensorBlock A) :
    Aᵀ=A ∧ Matrix.trace A=0 := by
  obtain ⟨M,m,rfl⟩ := h
  choose w hw using m
  have s (i : Fin 3) : (rightQuaternion (tensorAxis i)*M i)ᵀ=rightQuaternion (tensorAxis i)*M i := by
    rw [hw]
    funext b k
    fin_cases i <;> fin_cases b <;> fin_cases k <;>
      simp [tensorAxis,signedAxis,rightQuaternion,quaternionMatrix,
        Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  have t (i : Fin 3) : Matrix.trace (rightQuaternion (tensorAxis i)*M i)=0 := by
    rw [hw]
    fin_cases i <;> simp [Matrix.trace,Fin.sum_univ_four,tensorAxis,signedAxis,rightQuaternion,
      quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [Fin.sum_univ_three,Matrix.transpose_add,Matrix.transpose_add,s,s,s,
    Matrix.trace_add,Matrix.trace_add,t,t,t,zero_add,zero_add]
  exact ⟨rfl,rfl⟩

theorem inTensorBlock_iff (A : Mat4) : inTensorBlock A ↔ Aᵀ=A ∧ Matrix.trace A=0 :=
  ⟨symmetric_block,fun h => traceFree_block h.1 h.2⟩

end Ricci5.EguchiHanson.Link
