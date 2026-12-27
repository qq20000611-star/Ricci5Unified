import Ricci5.EguchiHansonRepresentatives
import Ricci5.EguchiHansonFrameWeitzenbock

/-! Uniqueness of the three left quaternion components of the tensor.
The sign on the axes accounts for the transpose in the two-form. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms Ricci5.PeriodMoments.QuaternionFrame
variable {q : Coeff} {u b : Family}

def tensorAxis (i : Fin 3) := -signedAxis i

set_option maxHeartbeats 1600000 in
theorem right_injective {B : Fin 3 → Mat4} (l : ∀ i, LeftForm (B i))
    (h : ∑ i, rightQuaternion (tensorAxis i)*B i=0) : ∀ i, B i=0 := by
  choose w hw using l
  have E (i j : Fin 4) := congrArg (fun M : Mat4 => M i j) h
  have e00 := E 0 0
  have e01 := E 0 1
  have e02 := E 0 2
  have e03 := E 0 3
  have e11 := E 1 1
  have e12 := E 1 2
  have e13 := E 1 3
  have e22 := E 2 2
  have e23 := E 2 3
  have e33 := E 3 3
  simp [hw,Fin.sum_univ_three,rightQuaternion,tensorAxis,signedAxis,quaternionMatrix,
    Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
    Matrix.tail_cons] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
  have z (i j : Fin 3) : w i j=0 := by
    fin_cases i <;> fin_cases j
    · change w 0 0=0
      linarith only [e00,e11,e22,e33]
    · change w 0 1=0
      linarith only [e03,e12]
    · change w 0 2=0
      linarith only [e02,e13]
    · change w 1 0=0
      linarith only [e03,e12]
    · change w 1 1=0
      linarith only [e00,e11,e22,e33]
    · change w 1 2=0
      linarith only [e01,e23]
    · change w 2 0=0
      linarith only [e02,e13]
    · change w 2 1=0
      linarith only [e01,e23]
    · change w 2 2=0
      linarith only [e00,e11,e22,e33]
  intro i
  rw [hw,show w i=0 from funext (z i)]
  funext b k
  fin_cases b <;> fin_cases k <;> simp [quaternionMatrix]

end Ricci5.EguchiHanson.Link
