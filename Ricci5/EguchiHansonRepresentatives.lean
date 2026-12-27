import Ricci5.EguchiHansonCylinderClosure
import Ricci5.EguchiHansonModeBridge

/-! The concrete skew endomorphism of a quaternion component, expressed
in the adapted frame. The transpose is from the convention ωᵢⱼ=⟨Aeᵢ,eⱼ⟩. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms Ricci5.PeriodMoments.QuaternionFrame
variable {q : Coeff} {u b : Family}

def imaginary (w : ℍ) : Vec := ![w.imI,w.imJ,w.imK]

def rotateCoeff (ψ : ℝ) (w : ℍ) : Vec :=
  ![Real.cos ψ*w.imI-Real.sin ψ*w.imJ,-(Real.sin ψ*w.imI)-Real.cos ψ*w.imJ,-w.imK]

def skewRep (ψ : ℝ) (w : ℍ) := quaternionMatrix (rotateCoeff ψ w)

def representative (a : ℝ) (q : Coeff) (p : Space4) :=
  skewRep (p 3) (q (shrink a (p 0),p 1,p 2,p 3))

theorem rep_left (a : ℝ) (q : Coeff) (p : Space4) : LeftForm (representative a q p) :=
  ⟨_,rfl⟩

theorem right_entries {w : ℍ} (hw : w.re=0) (k l : Fin 4) :
    inner ℝ (frame k*w) (frame l)=rightQuaternion (imaginary w) l k := by
  rw [Quaternion.inner_def]
  fin_cases k <;> fin_cases l <;>
    simp [frame,rightQuaternion,imaginary,Quaternion.re_mul,hw,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

set_option maxHeartbeats 1400000 in
theorem skew_rotate (ψ : ℝ) (w : ℍ) :
    transition ψ*skewRep ψ w*transition ψ=(rightQuaternion (imaginary w))ᵀ := by
  have cs : Real.cos ψ^2=1-Real.sin ψ^2 := by linarith [Real.sin_sq_add_cos_sq ψ]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [transition,skewRep,rotateCoeff,imaginary,quaternionMatrix,rightQuaternion,
      Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
      Matrix.tail_cons] <;> (try ring_nf) <;> (try simp only [cs]) <;> ring

theorem form_matrix (a : ℝ) (p : Space4) {w : ℍ} (hw : w.re=0) :
    quaternionForm a p w=
      let E : Mat4 := Matrix.of (orientedCoframe a p)
      Eᵀ*(rightQuaternion (imaginary w))ᵀ*E := by
  funext i j
  simp only [quaternionForm,right_entries hw,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem CompactPair.rep (h : CompactPair a q u b) (ha : 0<a) : Realizes a (representative a q) q := by
  intro x m
  let p := point a x.1 x.2
  have val : representative a q p=skewRep (p 3) (q x) := by
    change skewRep (p 3) (q (shrink a (radial a x.1),x.2))=_
    rw [shrink_radial ha m.1]
  have c : co a p=transition (p 3)*Matrix.of (orientedCoframe a p) :=
    (transition_coframe ha (point_chart ha m)).symm
  rw [form_matrix a p (h.imag _ m),pulledForm,val,c,Matrix.transpose_mul,transition_symm,←skew_rotate (p 3)]
  simp only [Matrix.mul_assoc]
  <;> rfl

end Ricci5.EguchiHanson.Link
