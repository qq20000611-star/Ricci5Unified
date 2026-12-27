import Ricci5.KummerMarkedConeForms
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The derivative of the radial quaternion marking preserves oriented
four-volume, also inside the transition annulus. After removing the frozen
rotation its difference from the identity has square zero. -/
noncomputable section
open Function
open scoped Quaternion
namespace Ricci5.Kummer.PeriodFrame

private theorem left_det (u : ℍ) :
    (ContinuousLinearMap.mul ℝ ℍ u).toLinearMap.det=(Quaternion.normSq u)^2 := by
  let b : Module.Basis (Fin 4) ℝ ℍ := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)
  have coords (v : ℍ) (i : Fin 4) : b.repr v i=![v.re,v.imI,v.imJ,v.imK] i := rfl
  have basis_val (i : Fin 4) : b i=
      ![(⟨1,0,0,0⟩:ℍ),⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩] i := by
    apply b.repr.injective
    rw [Module.Basis.repr_self]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [coords]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![u.re,-u.imI,-u.imJ,-u.imK; u.imI,u.re,-u.imK,u.imJ;
       u.imJ,u.imK,u.re,-u.imI; u.imK,-u.imJ,u.imI,u.re]
  have rep : LinearMap.toMatrix b b (ContinuousLinearMap.mul ℝ ℍ u).toLinearMap=M := by
    ext i j
    simp only [LinearMap.toMatrix_apply,basis_val,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mul_apply']
    fin_cases i <;> fin_cases j <;>
      simp [coords,M,Quaternion.re_mul,
        Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  rw [←LinearMap.det_toMatrix b,rep,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [M,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Quaternion.normSq_def']
  ring

private theorem det_of_radial_shear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (D : E →L[ℝ] E) (φ : E →L[ℝ] ℝ)
    (tangent : ∀ v, φ v=0 → D v=v) (radial : ∀ v, φ (D v)=φ v) :
    D.toLinearMap.det=1 := by
  let N : Module.End ℝ E := 1-D.toLinearMap
  have nil : IsNilpotent N := by
    refine ⟨2,?_⟩
    ext v
    change (v-D v)-D (v-D v)=0
    rw [tangent (v-D v) (by rw [map_sub,radial,sub_self]),sub_self]
  have e := N.eval_charpoly 1
  rw [nil.charpoly_eq_X_pow_finrank] at e
  simpa [N] using e.symm

private theorem radius_smooth : ContDiff ℝ (⊤ : ℕ∞) (Quaternion.normSq : ℍ → ℝ) := by
  have e : (Quaternion.normSq : ℍ → ℝ)=fun x => ‖x‖^2 := by
    funext x; rw [Quaternion.normSq_eq_norm_mul_self,sq]
  rw [e]; exact contDiff_norm_sq ℝ

private def radialProfile (a : ℝ) (q : ℍ) (r : ℝ) : ℍ :=
  blend q (Real.smoothTransition (r/a^2-1))

private theorem profile_smooth (a : ℝ) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (r : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (radialProfile a q) r := by
  let t (b : ℝ) := Real.smoothTransition (b/a^2-1)
  have ht : ContDiffAt ℝ (⊤ : ℕ∞) t r :=
    Real.smoothTransition.contDiff.contDiffAt.comp r ((contDiffAt_id.div_const _).sub contDiffAt_const)
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun b => segment q (t b)) r :=
    ((contDiffAt_const.sub ht).smul contDiffAt_const).add (ht.smul contDiffAt_const)
  have hn : (0:ℝ)<Quaternion.normSq (segment q (t r)) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (segment_lower hq hr
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
  exact ((((radius_smooth.contDiffAt.comp r hs).sqrt hn.ne').inv (Real.sqrt_pos.mpr hn).ne').smul hs)

theorem turn_det {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (x : ℍ) :
    (fderiv ℝ (turn a q) x).toLinearMap.det=1 := by
  let r : ℍ → ℝ := Quaternion.normSq
  let u := radialProfile a q (r x)
  let L := ContinuousLinearMap.mul ℝ ℍ (star u)
  let T := turn a q
  let D := L.comp (fderiv ℝ T x)
  have hu : Quaternion.normSq u=1 := blend_unit hq hr (transition_range a x)
  have left (y : ℍ) : L (u*y)=y := by
    change star u*(u*y)=y
    rw [←mul_assoc,Quaternion.star_mul_self,hu]; simp
  have hf : DifferentiableAt ℝ T x :=
    (turn_smoothAt contDiffAt_const ha contDiffAt_const contDiffAt_id hq hr).differentiableAt (by simp)
  have dr (y : ℍ) : DifferentiableAt ℝ r y := radius_smooth.differentiable (by simp) y
  have dp := (profile_smooth a hq hr (r x)).differentiableAt (by simp)
  have product := ((dp.hasFDerivAt.comp x (dr x).hasFDerivAt).fun_mul' (hasFDerivAt_id x)).fderiv
  have tan (v : ℍ) (hv : fderiv ℝ r x v=0) : D v=v := by
    change L (fderiv ℝ (fun y => (radialProfile a q ∘ r) y*id y) x v)=v
    rw [product]
    simpa [ContinuousLinearMap.comp_apply,hv,u,Function.comp_apply] using left v
  have identity : (fun y => r (L (T y)))=r := by
    funext y
    change Quaternion.normSq (star u*turn a q y)=Quaternion.normSq y
    rw [map_mul,Quaternion.normSq_star,hu,one_mul,turn_radius a hq hr]
  have center : L (T x)=x := left x
  have rd := congrArg (fun f : ℍ → ℝ => fderiv ℝ f x) identity
  change fderiv ℝ (r ∘ L ∘ T) x=fderiv ℝ r x at rd
  rw [fderiv_comp x (dr _) (L.differentiableAt.comp x hf),fderiv_comp x L.differentiableAt hf,
    L.fderiv] at rd
  simp only [comp_apply,center] at rd
  have one := det_of_radial_shear D (fderiv ℝ r x) tan
    (fun v => congrArg (fun F : ℍ →L[ℝ] ℝ => F v) rd)
  change (L.toLinearMap.comp (fderiv ℝ T x).toLinearMap).det=1 at one
  rwa [LinearMap.det_comp,left_det,Quaternion.normSq_star,hu,one_pow,one_mul] at one

end Ricci5.Kummer.PeriodFrame

namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

theorem twist_det {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (x : C2) :
    (fderiv ℝ (twist a q) x).toLinearMap.det=1 := by
  have hf : DifferentiableAt ℝ (turn a q) (quat x) :=
    (turn_smoothAt contDiffAt_const ha contDiffAt_const contDiffAt_id hq hr).differentiableAt (by simp)
  change (fderiv ℝ (quat.symm ∘ turn a q ∘ quat) x).toLinearMap.det=1
  rw [fderiv_comp x quat.symm.differentiableAt (hf.comp x quat.differentiableAt),
    fderiv_comp x hf quat.differentiableAt,quat.symm.fderiv,quat.fderiv]
  exact (LinearMap.det_conj _ quat.symm.toLinearEquiv).trans (turn_det ha hq hr _)

private theorem complex_det_area (F : C2 →L[ℂ] C2) :
    F.toLinearMap.det=area (F (1,0)) (F (0,1)) := by
  let b := Module.Basis.finTwoProd ℂ
  have coord (v : C2) (i : Fin 2) : b.repr v i=![v.1,v.2] i := rfl
  rw [←LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coord,b,area,mul_comm]

theorem encode_det (s : Bool) {x : C2} (hx : lead s x≠0) :
    (fderiv ℝ (encodeFlat s) x).toLinearMap.det=4 := by
  have hd := (encode_analytic s hx).differentiableAt (by simp)
  let F := fderiv ℂ (encodeFlat s) x
  rw [hd.fderiv_restrictScalars ℝ]
  change (F.toLinearMap.restrictScalars ℝ).det=4
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,complex_det_area]
  have h := (encode_pullbacks s hx).2.1 (1,0) (0,1)
  change (if s then (1/2 : ℂ) else -(1/2:ℂ))*area (F (1,0)) (F (0,1))=area (1,0) (0,1) at h
  have hr : area (1,0) (0,1)=(1:ℂ) := by simp [area]
  rw [hr] at h
  cases s <;> simp at h <;>
    first | rw [show area (F (1,0)) (F (0,1))=2 by linear_combination (2:ℂ)*h]; norm_num [Complex.normSq_apply]
          | rw [show area (F (1,0)) (F (0,1))= -2 by linear_combination (-2:ℂ)*h]; norm_num [Complex.normSq_apply]

theorem lift_det (s : Bool) {x : C2} (hx : x.2≠0) :
    (fderiv ℝ (capLift s x.2) x).toLinearMap.det=1/4 := by
  let L := capLift s x.2
  have hn : lead s (L x)≠0 := by
    change lead s (flatPair s x.1 (localRoot x.2 x.2))≠0
    rw [lead_flatPair,localRoot_center hx]; exact root_ne_zero hx
  have e := (lift_encode_germ s hx hx).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (((encode_analytic s hn).restrict_scalars ℝ).differentiableAt (by simp))
    (((capLift_analytic s hx).restrict_scalars ℝ).differentiableAt (by simp)),fderiv_id] at e
  have d := congrArg (fun F : C2 →L[ℝ] C2 => F.toLinearMap.det) e
  change ((fderiv ℝ (encodeFlat s) (L x)).toLinearMap.comp (fderiv ℝ L x).toLinearMap).det=LinearMap.id.det at d
  rw [LinearMap.det_comp,encode_det s hn,LinearMap.det_id] at d
  change (fderiv ℝ L x).toLinearMap.det=1/4
  linarith

end Ricci5.Kummer.Forms
