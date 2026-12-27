import Ricci5.EguchiHansonRepresentatives

/-! Factor the rotating tensor modes in the actual adapted frame for
every imaginary quaternion, rather than only the radial period mode. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms Ricci5.PeriodMoments.QuaternionFrame
variable {q : Coeff} {u b : Family}

set_option maxHeartbeats 2300000 in
theorem entries_mode (k : Fin 3) {w : ℍ} (h : w.re=0) :
    entries (mode k w)=generator k*rightQuaternion (imaginary w) := by
  funext i j
  change inner ℝ (frame k.succ*(frame j*w)) (frame i)=_
  rw [Quaternion.inner_def]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [frame,Quaternion.re_mul,h,Matrix.mul_apply,Fin.sum_univ_four,generator,
      quaternionMatrix,rightQuaternion,imaginary,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

def spinning (ψ : ℝ) : Fin 3 → Mat4 :=
  ![Real.cos ψ • generator 0-Real.sin ψ • generator 1,
    Real.sin ψ • generator 0+Real.cos ψ • generator 1,generator 2]

theorem spinning_mode (ψ : ℝ) (k : Fin 3) {w : ℍ} (h : w.re=0) :
    entries (rotatedMode ψ w k)=spinning ψ k*rightQuaternion (imaginary w) := by
  fin_cases k <;> simp [rotatedMode,spinning,entries_sub,entries_add,entries_smul,entries_mode _ h,
    Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul]

set_option maxHeartbeats 1800000 in
theorem spinning_factor (ψ : ℝ) (k : Fin 3) :
    transition ψ*spinning ψ k=rightQuaternion (signedAxis k)*transition ψ := by
  have cs : Real.cos ψ^2=1-Real.sin ψ^2 := by linarith [Real.sin_sq_add_cos_sq ψ]
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [transition,spinning,signedAxis,
    generator,quaternionMatrix,rightQuaternion,Matrix.mul_apply,Fin.sum_univ_four,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
      (try ring_nf) <;> (try simp only [cs]) <;> ring

theorem right_skew (v : Vec) : (rightQuaternion v)ᵀ= -rightQuaternion v := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rightQuaternion]

theorem right_neg (v : Vec) : rightQuaternion (-v)= -rightQuaternion v := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rightQuaternion]

theorem factor_mode (ψ : ℝ) (k : Fin 3) {w : ℍ} (h : w.re=0) :
    adaptedEntries ψ (rotatedMode ψ w k)=rightQuaternion (-signedAxis k)*skewRep ψ w := by
  have e := congrArg (fun A : Mat4 => transition ψ*A*transition ψ) (skew_rotate ψ w)
  simp only [←Matrix.mul_assoc,transition_square,Matrix.one_mul,right_skew] at e
  rw [Matrix.mul_assoc,transition_square,Matrix.mul_one] at e
  rw [adaptedEntries,spinning_mode ψ k h,←Matrix.mul_assoc,spinning_factor,
    transition_symm,right_neg,e]
  simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,neg_neg]

end Ricci5.EguchiHanson.Link
