import Ricci5.KummerB3RicciVariation

/-! # Both diagonal blocks of the trace-free action vanish -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Ricci5.LocalMetric

namespace Forms
set_option maxHeartbeats 1600000

theorem negative_coordinates {B : Mat} (h : NegativeForm B) :
    ∃ b, B = quaternionMatrix b := by
  have a := orthogonal (positive_quaternion ![1,0,0]) h
  have b := orthogonal (positive_quaternion ![0,1,0]) h
  have c := orthogonal (positive_quaternion ![0,0,1]) h
  simp [tensorPair,rightQuaternion,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] at a b c
  have e (i j) := skew_entry h.1 i j
  refine ⟨![B 1 0,B 2 0,B 3 0],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
      Matrix.tail_cons] <;>
    linarith [e 0 0,e 1 1,e 2 2,e 3 3,e 0 1,e 0 2,e 0 3,e 1 2,e 1 3,e 2 3]

theorem anti_left (a b : Fin 3 → ℝ) :
    J (quaternionMatrix a) (quaternionMatrix b) + J (quaternionMatrix b) (quaternionMatrix a) =
      (2*(a ⬝ᵥ b)) • (1 : Mat) := by
  ext i j
  simp only [J,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix,Fin.sum_univ_four,
    dotProduct,Fin.sum_univ_three,Fin.ext_iff,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem pair_comm (A B : Mat) : pair A B = pair B A := by rw [pair,pair,tensor_swap]
theorem J_comm (S A B : Mat) (s : Sᵀ=S) : tensorPair S (J A B) = tensorPair S (J B A) := by
  rw [← tensor_transpose,s,J,transpose_mul,transpose_transpose]; rfl
theorem trace_pair (S : Mat) : tensorPair S 1 = S.trace := by
  rw [as_trace,transpose_one,Matrix.mul_one]
theorem pair_smul (c : ℝ) (S V : Mat) :
    tensorPair S (c • V) = c*tensorPair S V := by
  rw [tensor_swap, tensor_swap S]
  exact contract_smul _ _ _

theorem adjoint {S : Mat} (s : Sᵀ=S) {A B : Mat} (a : Aᵀ= -A) (b : Bᵀ= -B) :
    pair (action S A) B = pair A (action S B) := by
  rw [pair_comm A,contraction a b s,contraction b a s,J_comm S A B s]

theorem negative_pair {S : Mat} (s : Sᵀ = S) (t : S.trace = 0)
    {A B : Mat} (a : NegativeForm A) (b : NegativeForm B) : pair (action S A) B = 0 := by
  rw [contraction a.1 b.1 s]
  obtain ⟨x,rfl⟩ := negative_coordinates a
  obtain ⟨y,rfl⟩ := negative_coordinates b
  have e := congrArg (tensorPair S) (anti_left x y)
  rw [tensor_swap S (_+_),tensor_add,tensor_swap _ S,tensor_swap _ S,
    J_comm S (quaternionMatrix y) (quaternionMatrix x) s,pair_smul,trace_pair,t,mul_zero] at e
  linarith

theorem positive_pair {S : Mat} (s : Sᵀ=S) (t : S.trace=0) (a b : Fin 3 → ℝ) :
    pair (action S (rightQuaternion a)) (rightQuaternion b) = 0 := by
  rw [pair_comm,pair,orthogonal (positive_quaternion b) (switches s t a),zero_div]

theorem cross_pair {S : Mat} (s : Sᵀ=S) (t : S.trace=0) (a b : Fin 3 → ℝ) :
    pair (action S (rightQuaternion a)) (action S (quaternionMatrix b)) = 0 := by
  rw [pair_comm,negative_pair s t (negative_quaternion b) (switches s t a)]

end Forms
end Ricci5.Kummer.Projection.Tensor
