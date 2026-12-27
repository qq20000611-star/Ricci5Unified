import Ricci5.EguchiHansonAngularPair
import Ricci5.EguchiHansonEulerAffineTensor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two real parts of the smooth affine cross term are the other two
actual TT Euler modes. The change of sign on the second affine chart is
fixed by the O(-2) transition. -/
noncomputable section
open Set Function Filter Topology Matrix
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms LocalMetric

private theorem phase_add (a b : ℝ) : phase a*phase b=phase (a+b) := by
  unfold phase; rw [←Complex.exp_add,Complex.ofReal_add,add_mul]

private theorem euler_horizontal_complex {a : ℝ} {x : Space4} (hx : x∈EguchiHanson.chart a) (v : Space4) :
    (eulerTangent a x v).1/(CapMetric.weight (eulerPoint a x).1:ℂ)=
      phase (-x 2)*((v 1:ℂ)-Complex.I*((Real.sin (x 1)*v 2:ℝ):ℂ))/2 := by
  let c := Real.cos (x 1/2)
  let s := Real.sin (x 1/2)
  have hc : (c:ℂ)≠0 := by exact_mod_cast (half_cos_pos hx).ne'
  rw [euler_weight hx,show Real.sin (x 1)=2*s*c by
    simpa only [show 2*(x 1/2)=x 1 by ring,s,c] using Real.sin_two_mul (x 1/2)]
  change phase (-x 2)*(((v 1/(2*c^2):ℝ):ℂ)-Complex.I*((s/c*v 2:ℝ):ℂ))/((1/c^2:ℝ):ℂ)=_
  push_cast; field_simp [hc]

private theorem angular_euler_factor {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    let V := adaptedForm a x *ᵥ v
    angularPair (eulerPoint a x) (eulerTangent a x v)=
      2*((V 1:ℂ)-Complex.I*(V 2:ℂ))*((V 0:ℂ)+Complex.I*(V 3:ℂ)) := by
  dsimp only
  let R := x 0
  let d := discRoot a R
  have rp : (R:ℂ)≠0 := by exact_mod_cast (ha.trans hx.1).ne'
  have dp : (d:ℂ)≠0 := by exact_mod_cast (disc_pos ha hx.1).ne'
  rw [angularPair,mul_div_right_comm,euler_horizontal_complex hx,vertical_euler ha hx,coframe_values]
  simp only [cons_val_zero,cons_val_one,cons_val_two,cons_val_three,head_cons,tail_cons]
  rw [show phase (-x 2)*((v 1:ℂ)-Complex.I*((Real.sin (x 1)*v 2:ℝ):ℂ))/2*
       (phase (x 3+x 2)*(((2*R^3/d*v 0:ℝ):ℂ)+Complex.I*((d*(v 3+Real.cos (x 1)*v 2):ℝ):ℂ)))=
       (phase (-x 2)*phase (x 3+x 2))*((v 1:ℂ)-Complex.I*((Real.sin (x 1)*v 2:ℝ):ℂ))/2*
         (((2*R^3/d*v 0:ℝ):ℂ)+Complex.I*((d*(v 3+Real.cos (x 1)*v 2):ℝ):ℂ)) by ring]
  rw [phase_add,show -x 2+(x 3+x 2)=x 3 by ring]
  change phase (x 3)*_/2*_ = 2*((((R/2*(Real.cos (x 3)*v 1+Real.sin (x 3)*Real.sin (x 1)*v 2)):ℝ):ℂ)-
    Complex.I*((R/2*(-Real.sin (x 3)*v 1+Real.cos (x 3)*Real.sin (x 1)*v 2):ℝ):ℂ))*
      (((R^2/d*v 0:ℝ):ℂ)+Complex.I*((d/(2*R)*(v 3+Real.cos (x 1)*v 2):ℝ):ℂ))
  rw [phase,Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin]
  push_cast
  field_simp [rp,dp]
  ring_nf
  simp [Complex.I_sq] <;> ring

private theorem horizontal_mode_components (V : Space4) :
    V ⬝ᵥ (modeMatrix (Pi.single 0 1) *ᵥ V)=2*(V 0*V 2-V 1*V 3) ∧
    V ⬝ᵥ (modeMatrix (Pi.single 1 1) *ᵥ V)= -2*(V 0*V 1+V 2*V 3) := by
  constructor <;> simp [dotProduct,mulVec,Fin.sum_univ_four,modeMatrix,Matrix.mul_apply,
    rightQuaternion,generator,quaternionMatrix,Fin.ext_iff,cons_val_two,cons_val_three,head_cons,tail_cons] <;> ring

theorem angular_kernel_modes {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    let V := adaptedForm a x *ᵥ v
    let Z := angularPair (eulerPoint a x) (eulerTangent a x v)
    V ⬝ᵥ (tensorMode a (Pi.single 0 1) x *ᵥ V)=modeAmplitude a (x 0)*(-Z.im) ∧
    V ⬝ᵥ (tensorMode a (Pi.single 1 1) x *ᵥ V)=modeAmplitude a (x 0)*(-Z.re) := by
  dsimp only
  let V := adaptedForm a x *ᵥ v
  obtain ⟨one,two⟩ := horizontal_mode_components V
  simp only [angular_euler_factor ha hx,tensorMode,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  change _*(V ⬝ᵥ (modeMatrix (Pi.single 0 1) *ᵥ V))=_ ∧ _*(V ⬝ᵥ (modeMatrix (Pi.single 1 1) *ᵥ V))=_
  rw [one,two]
  constructor <;> congr 1 <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] <;> dsimp only [V] <;> ring

end Ricci5.Kummer.EHBolt
