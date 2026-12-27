import Ricci5.KummerWirtinger

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coordinate and directional forms of ∂ and ∂̄, and their product
as the actual complex line Laplacian used in the EH affine charts. -/
noncomputable section
open Function
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm CapMetric

def component (v : C2) : Fin 2 → ℂ := ![v.1,v.2]
def coord (i : Fin 2) : Scalar := if i=0 then pack Prod.fst contDiff_fst else pack Prod.snd contDiff_snd

theorem dir_coord (i : Fin 2) (v : C2) : dir v (coord i)=C (component v i) := by
  apply ext; intro p; fin_cases i
  · change fderiv ℝ Prod.fst p v=v.1
    rw [(hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).fderiv]; rfl
  · change fderiv ℝ Prod.snd p v=v.2
    rw [(hasFDerivAt_snd (𝕜:=ℝ) (p:=p)).fderiv]; rfl

theorem Z_coord (i j : Fin 2) : Z i (coord j)=if i=j then 1 else 0 := by
  apply ext; intro p
  fin_cases i <;> fin_cases j <;> norm_num [W,dir_coord,component,axis,sign,Complex.I_mul_I,smul_eq_mul]

theorem B_coord (i j : Fin 2) : B i (coord j)=0 := by
  apply ext; intro p
  fin_cases i <;> fin_cases j <;> norm_num [W,dir_coord,component,axis,sign,Complex.I_mul_I,smul_eq_mul]

private theorem dir_vec_add (v u : C2) (f : Scalar) : dir (v+u) f=dir v f+dir u f := by
  apply ext; intro p; simp

private theorem dir_vec_real (c : ℝ) (v : C2) (f : Scalar) : dir (c • v) f=C (c:ℂ)*dir v f := by
  apply ext; intro p; simp [Complex.real_smul]

theorem dir_vec_complex (z : ℂ) (v : C2) (f : Scalar) :
    dir (z • v) f=C (z.re:ℂ)*dir v f+C (z.im:ℂ)*dir (Complex.I • v) f := by
  have he : z • v=z.re • v+z.im • (Complex.I • v) := by
    calc
      z • v = ((z.re:ℂ)+(z.im:ℂ)*Complex.I) • v := by rw [Complex.re_add_im]
      _ = _ := by rw [add_smul,mul_smul]; rfl
  rw [he,dir_vec_add,dir_vec_real,dir_vec_real]

theorem W_vec_add (b : Bool) (v u : C2) (f : Scalar) : W b (v+u) f=W b v f+W b u f := by
  simp only [W,dir_vec_add,smul_add]
  ring

theorem W_vec_complex (b : Bool) (z : ℂ) (v : C2) (f : Scalar) :
    W b (z • v) f=C (if b then star z else z)*W b v f := by
  unfold W
  rw [smul_smul,dir_vec_complex z,dir_vec_complex (Complex.I*z)]
  apply ext; intro p
  cases b <;> apply Complex.ext <;>
    simp [sign,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

theorem W_decompose (b : Bool) (v : C2) (f : Scalar) :
    W b v f=∑ i, C (if b then star (component v i) else component v i)*W b (axis i) f := by
  have he : v=v.1 • axis 0+v.2 • axis 1 := by ext <;> simp [axis,smul_eq_mul]
  conv_lhs => rw [he,W_vec_add,W_vec_complex,W_vec_complex]
  rw [Fin.sum_univ_two]; rfl

theorem mixed_decompose (v : C2) (f : Scalar) :
    W false v (W true v f)=∑ i, ∑ j, C (component v i)*C (star (component v j))*Z i (B j f) := by
  rw [W_decompose false,W_decompose true]
  simp only [Bool.false_eq_true,if_false,if_true,Fin.sum_univ_two,W_add,W_mul,W_C,zero_mul,zero_add]
  ring

private theorem second_line (f : Scalar) (p v : C2) :
    deriv (deriv fun t : ℝ => (f.val (p+t • v)).re) 0=((dir v (dir v f)).val p).re := by
  let l := fun t : ℝ => p+t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [l,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
  have hd (g : Scalar) (t : ℝ) : HasDerivAt (fun t => (g.val (l t)).re) (((dir v g).val (l t)).re) t := by
    exact (Complex.reCLM.hasFDerivAt.comp (l t) (diff g _).hasFDerivAt).comp_hasDerivAt t (hl t)
  change deriv (deriv (fun t => (f.val (l t)).re)) 0=_
  rw [show deriv (fun t => (f.val (l t)).re) = fun t => ((dir v f).val (l t)).re from funext fun t => (hd f t).deriv]
  simpa [l] using (hd (dir v f) 0).deriv

theorem mixed_levi (f : Scalar) (p v : C2) :
    ((W false v (W true v f)).val p).re=lineLevi (fun x => (f.val x).re) p v := by
  rw [lineLevi,second_line,second_line]
  simp only [W,dir_mul,dir_C,dir_add,zero_mul,zero_add]
  rw [dir_comm v (Complex.I • v)]
  simp [sign,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

end Ricci5.Kummer.Wirtinger
