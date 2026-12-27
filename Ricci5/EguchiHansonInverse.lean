import Ricci5.KummerKahlerSymbol
import Ricci5.KummerWirtingerCoordinates
import Ricci5.EguchiHansonDualNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In the two affine Eguchi–Hanson charts half the inverse Hermitian
matrix has determinant one. Its columns are divergence free even on the
zero section. All derivatives below are computed on the smooth metric. -/
noncomputable section
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric Wirtinger

def hfun : Scalar := 1+cj (coord 0)*coord 0
def qfun (a : ℝ) (ha : 0<a) : Scalar := pack (fun p => (Q a p : ℂ))
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.add
    ((normSq_smooth.comp contDiff_snd).mul ((weight_smooth.comp contDiff_fst).pow 2))).sqrt
      (fun p => (add_pos_of_pos_of_nonneg (pow_pos ha 4) (fibreSquare_nonneg p)).ne')))

@[simp] theorem coord_s (p : C2) : (coord 0).val p=p.1 := rfl
@[simp] theorem coord_k (p : C2) : (coord 1).val p=p.2 := rfl
theorem hfun_val (p : C2) : hfun.val p=(CapMetric.weight p.1:ℂ) := (complex_weight _).symm
@[simp] theorem qfun_val {a : ℝ} (ha : 0<a) (p : C2) : (qfun a ha).val p=(Q a p:ℂ) := rfl

def reciprocal (f : Scalar) (hf : ∀ p, f.val p≠0) : Scalar :=
  pack (fun p => (f.val p)⁻¹) ((smooth f).inv hf)

@[simp] theorem reciprocal_val (f : Scalar) (hf : ∀ p, f.val p≠0) (p : C2) :
    (reciprocal f hf).val p=(f.val p)⁻¹ := rfl

theorem W_reciprocal (b : Bool) (v : C2) (f : Scalar) (hf : ∀ p, f.val p≠0) (p : C2) :
    (W b v (reciprocal f hf)).val p= -(W b v f).val p/(f.val p)^2 := by
  have e : f*reciprocal f hf=1 := Wirtinger.ext fun x => by simp [hf x]
  have e' := congrArg (fun g : Scalar => atPoint p (W b v g)) e
  simp only [W_mul,W_one,atPoint_apply,add_apply,mul_apply,reciprocal_val,zero_apply] at e'
  field_simp [hf p] at e' ⊢
  linear_combination e'

def hinv := reciprocal hfun (fun p => by rw [hfun_val]; exact_mod_cast (weight_pos p.1).ne')
def qinv (a : ℝ) (ha : 0<a) := reciprocal (qfun a ha) (fun p => by rw [qfun_val]; exact_mod_cast (Q_pos ha p).ne')

theorem Z_hfun (i : Fin 2) : Z i hfun=if i=0 then cj (coord 0) else 0 := by
  simp only [hfun,W_add,W_one,W_mul,W_cj,Bool.not_false,B_coord,cj_zero,Z_coord,zero_mul,zero_add]
  split <;> simp

theorem qfun_square {a : ℝ} (ha : 0<a) :
    qfun a ha*qfun a ha=C ((a^4:ℝ):ℂ)+cj (coord 1)*coord 1*hfun*hfun := by
  apply Wirtinger.ext; intro p
  have e : (Q a p)^2=a^4+fibreSquare p :=
    Real.sq_sqrt (add_pos_of_pos_of_nonneg (pow_pos ha 4) (fibreSquare_nonneg p)).le
  have ec := congrArg Complex.ofReal e
  simp only [Complex.ofReal_pow,Complex.ofReal_add,fibreSquare,Complex.ofReal_mul] at ec
  simp only [atPoint_apply,mul_apply,add_apply,qfun_val,C_apply,cj_apply,coord_k,hfun_val,
    Complex.ofReal_pow]
  rw [←show (Complex.normSq p.2:ℂ)=star p.2*p.2 from Complex.normSq_eq_conj_mul_self]
  linear_combination ec

theorem Z_qfun_point {a : ℝ} (ha : 0<a) (i : Fin 2) (p : C2) :
    (Z i (qfun a ha)).val p=if i=0 then star p.2*p.2*(CapMetric.weight p.1:ℂ)*star p.1/(Q a p:ℂ)
      else star p.2*(CapMetric.weight p.1:ℂ)^2/(2*(Q a p:ℂ)) := by
  have e := congrArg (fun g : Scalar => atPoint p (Z i g)) (qfun_square ha)
  simp only [W_mul,W_add,W_C,W_cj,Bool.not_false,B_coord,cj_zero,Z_coord,Z_hfun,zero_mul,
    zero_add,atPoint_apply,mul_apply,add_apply,cj_apply,coord_k,qfun_val,hfun_val] at e
  have hn : (Q a p:ℂ)≠0 := by exact_mod_cast (Q_pos ha p).ne'
  fin_cases i
  · simp at e ⊢
    field_simp [hn]
    linear_combination e/2
  · simp at e ⊢
    field_simp [hn]
    linear_combination e

/-- Half the inverse complex metric in the order (s,k). -/
def inverse (a : ℝ) (ha : 0<a) : Mat :=
  let s:=coord 0
  let k:=coord 1
  let r:=qinv a ha
  let q:=qfun a ha
  ![![C (1/2)*hfun*hfun*r,-(hfun*cj k*s*r)],
    ![-(hfun*k*cj s*r),C 2*(cj k*k*cj s*s*r+q*hinv*hinv)]]

def frame (p : C2) (i : Fin 2) : C2 := if i=0 then horizontal p else alongFibre
def frameWeight (a : ℝ) (p : C2) (i : Fin 2) : ℝ :=
  if i=0 then (CapMetric.weight p.1)^2/(2*Q a p) else 2*Q a p/(CapMetric.weight p.1)^2

theorem frameWeight_pos {a : ℝ} (ha : 0<a) (p : C2) (i : Fin 2) : 0<frameWeight a p i := by
  have := weight_pos p.1
  have := Q_pos ha p
  unfold frameWeight
  split <;> positivity

theorem inverse_frame {a : ℝ} (ha : 0<a) (p : C2) (i j : Fin 2) :
    atPoint p (inverse a ha i j)=∑ k, (frameWeight a p k:ℂ)*
      component (frame p k) i*star (component (frame p k) j) := by
  have hr : (Q a p:ℂ)≠0 := by exact_mod_cast (Q_pos ha p).ne'
  have hh : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  have htwo : starRingEnd ℂ (2:ℂ)=2 := star_ofNat 2
  fin_cases i <;> fin_cases j <;>
    simp [inverse,Fin.sum_univ_two,frameWeight,frame,component,horizontal,alongFibre,coefficient,
      qinv,hinv,hfun_val,htwo] <;>
    field_simp [hr,hh]

theorem inverse_volume {a : ℝ} (ha : 0<a) : KahlerVolume (inverse a ha) where
  herm i j := Wirtinger.ext fun p => by
    change star (atPoint p (inverse a ha i j))=atPoint p (inverse a ha j i)
    rw [inverse_frame ha,inverse_frame ha]
    simp [Fin.sum_univ_two,star_mul']; ring
  det_one := by
    apply Wirtinger.ext; intro p
    have hr : (Q a p:ℂ)≠0 := by exact_mod_cast (Q_pos ha p).ne'
    have hh : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
    simp only [atPoint_apply,det,inverse,Matrix.cons_val_zero,Matrix.cons_val_one,sub_apply,mul_apply,neg_apply,
      add_apply,one_apply,C_apply,cj_apply,coord_s,coord_k,qinv,hinv,reciprocal_val,qfun_val,hfun_val]
    field_simp [hr,hh]; ring
  div j := by
    apply Wirtinger.ext; intro p
    have hr : (Q a p:ℂ)≠0 := by exact_mod_cast (Q_pos ha p).ne'
    have hh : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
    fin_cases j <;>
      simp [inverse,Matrix.cons_val_zero,Matrix.cons_val_one,W_add,W_neg,W_mul,W_cj,
        Z_coord,B_coord,Z_hfun,cj_zero,qinv,hinv,W_reciprocal,Z_qfun_point, hfun_val] <;>
      field_simp [hr,hh] <;>
      rw [complex_weight] <;> simp only [starRingEnd_apply] <;> ring

end Ricci5.Kummer.EHMaximum
