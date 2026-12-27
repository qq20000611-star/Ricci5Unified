import Ricci5.KummerWirtingerCoordinates
import Ricci5.KummerKahlerSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For a genuine real one-form, the (2,0) part and the Hermitian trace
of its exterior derivative in terms of its two complex coefficients. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm

def realForm (w : Vec) : Forms.One C2 ℝ := fun p =>
  Complex.reCLM.comp ((w 0).val p • (ContinuousLinearMap.fst ℝ ℂ ℂ)+
    (w 1).val p • (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem realForm_apply (w : Vec) (p t : C2) :
    realForm w p t=((w 0).val p*t.1+(w 1).val p*t.2).re := rfl

theorem realForm_smooth (w : Vec) : ContDiff ℝ (⊤ : ℕ∞) (realForm w) := by
  have hs (f : Scalar) (P : C2 →L[ℝ] ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => f.val x • P) :=
    ((ContinuousLinearMap.lsmul ℝ ℂ (E:=C2 →L[ℝ] ℂ)).flip P).contDiff.comp (smooth f)
  exact contDiff_const.clm_comp ((hs (w 0) _).add (hs (w 1) _))

private theorem form_derivative (w : Vec) (p v t : C2) :
    fderiv ℝ (realForm w) p v t=((dir v (w 0)).val p*t.1+(dir v (w 1)).val p*t.2).re := by
  let ev := (ContinuousLinearMap.apply ℝ ℝ) t
  let g := w 0*C t.1+w 1*C t.2
  have hg : ev ∘ realForm w=Complex.reCLM ∘ g.val := rfl
  have h := congrArg (fun f : C2 → ℝ => fderiv ℝ f p v) hg
  change fderiv ℝ (ev ∘ realForm w) p v=fderiv ℝ (Complex.reCLM ∘ g.val) p v at h
  rw [(ev.hasFDerivAt.comp p ((realForm_smooth w).differentiable (by norm_num) p).hasFDerivAt).fderiv,
    (Complex.reCLM.hasFDerivAt.comp p (diff g p).hasFDerivAt).fderiv] at h
  change fderiv ℝ (realForm w) p v t=((dir v g).val p).re at h
  simpa only [g,dir_add,dir_mul,dir_C,mul_zero,add_zero,add_apply,mul_apply,C_apply] using h

def row (b : Bool) (w : Vec) (p v t : C2) : ℂ :=
  (W b v (w 0)).val p*t.1+(W b v (w 1)).val p*t.2

private theorem split_dir (v : C2) (f : Scalar) : dir v f=W false v f+W true v f := by
  apply ext; intro p; simp [W,sign]; ring

theorem exterior_row (w : Vec) (p v t : C2) :
    Forms.dOne (realForm w) p ![v,t]=(row false w p v t+row true w p v t-
      row false w p t v-row true w p t v).re := by
  rw [Forms.dOne_apply ((realForm_smooth w).differentiable (by norm_num) p),form_derivative,form_derivative]
  simp only [split_dir,add_apply,row,add_mul,Complex.add_re,Complex.sub_re]
  ring

private theorem row_left (b : Bool) (w : Vec) (p v t : C2) :
    row b w p (Complex.I • v) t=(if b then -Complex.I else Complex.I)*row b w p v t := by
  cases b <;> simp [row,W_vec_complex] <;> ring

private theorem row_right (b : Bool) (w : Vec) (p v t : C2) :
    row b w p v (Complex.I • t)=Complex.I*row b w p v t := by
  simp [row,smul_eq_mul]; ring

theorem exterior_trace (w : Vec) (p v : C2) :
    Forms.dOne (realForm w) p ![v,Complex.I • v]= -2*(row true w p v v).im := by
  rw [exterior_row]
  simp [row_left,row_right,Complex.mul_re,Complex.add_re]
  ring

private theorem expand_row (b : Bool) (w : Vec) (p v t : C2) :
    row b w p v t=
     ((if b then star v.1 else v.1)*(W b (axis 0) (w 0)).val p+
      (if b then star v.2 else v.2)*(W b (axis 1) (w 0)).val p)*t.1+
     ((if b then star v.1 else v.1)*(W b (axis 0) (w 1)).val p+
      (if b then star v.2 else v.2)*(W b (axis 1) (w 1)).val p)*t.2 := by
  rw [row,W_decompose b v (w 0),W_decompose b v (w 1),Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

theorem holomorphic_row (w : Vec) (p v t : C2) :
    row false w p v t-row false w p t v=(v.1*t.2-v.2*t.1)*(curl w).val p := by
  simp only [expand_row,Bool.false_eq_true,if_false,
    curl,sub_apply]
  ring

theorem exterior_cross_real (w : Vec) (p v t : C2) :
    Forms.dOne (realForm w) p ![v,t]-Forms.dOne (realForm w) p ![Complex.I • v,Complex.I • t]=
      2*((v.1*t.2-v.2*t.1)*(curl w).val p).re := by
  rw [←holomorphic_row,exterior_row,exterior_row]
  simp [row_left,row_right,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.add_re]
  ring

theorem exterior_cross_imag (w : Vec) (p v t : C2) :
    Forms.dOne (realForm w) p ![v,Complex.I • t]+Forms.dOne (realForm w) p ![Complex.I • v,t]=
      -2*((v.1*t.2-v.2*t.1)*(curl w).val p).im := by
  rw [←holomorphic_row,exterior_row,exterior_row]
  simp [row_left,row_right,Complex.mul_re,Complex.sub_im,Complex.add_re,Complex.sub_re]
  ring

theorem row_trace (w : Vec) (p v : C2) :
    row true w p v v=∑ b, ∑ i, component v i*star (component v b)*(B b (w i)).val p := by
  simp only [expand_row,Fin.sum_univ_two,if_true,component,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end Ricci5.Kummer.Wirtinger
