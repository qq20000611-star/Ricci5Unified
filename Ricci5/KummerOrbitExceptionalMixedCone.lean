import Ricci5.KummerOrbitExceptionalCancellation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


def coneMixed (m : Marking) (e : ℍ) (x : C2) := formPfCross
  (bundled (signedCone m false) x - bundled (signedCone m true) x) (bundled (markedLift m e) x)

theorem pf_expand_scaled (A B : Two) (t : ℝ) :
    formPf (A + t • B) = formPf A + t^2 * formPf B + t * formPfCross B A := by
  have a : formPf (t • B) = t^2 * formPf B := by
    simp only [formPf,pf,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring
  have b : formPfCross (t • B) A = t * formPfCross B A := by
    rw [←crossFunctional_apply,map_smul,smul_eq_mul,crossFunctional_apply]
  rw [cross_commute,formPfCross,a] at b
  linarith

theorem cancelled_sum (m : Marking) {e : ℍ} (he : e.re = 0) {x : C2} (hx : 0 < flatNorm x) :
    formPf (bundled (cancelled m e false) x) + formPf (bundled (cancelled m e true) x) =
      2 * Quaternion.normSq e + 2 * coneAxis m e ^ 2 +
        4 * coneAxis m e ^ 2 * coneDefect m x - coneAxis m e * coneMixed m e x := by
  rw [cancelled_eval m e false hx,cancelled_eval m e true hx,pf_expand_scaled,pf_expand_scaled,
    markedLift_square m he hx,signedCone_square m false hx,signedCone_square m true hx]
  unfold coneMixed
  rw [←crossFunctional_apply _ (_ - _),map_sub,crossFunctional_apply,crossFunctional_apply]
  simp only [cancelWeight,Bool.false_eq_true,↓reduceIte,coneDefect]
  ring

theorem coneMixed_outside (m : Marking) (e : ℍ) {z : C2} (hz : 2*m.scale.S < flatNorm z) :
    coneMixed m e z = 0 := by
  have p : 0 < flatNorm z := lt_trans (mul_pos (by norm_num) m.scale.hS) hz
  have a : bundled (signedCone m false) z = bundled (signedCone m true) z := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,
      bundled_apply (signedCone_exact _ false p),bundled_apply (signedCone_exact _ true p),
      signedCone_outer _ false hz,signedCone_outer _ true hz]
  rw [coneMixed,a,sub_self,cross_commute,cross_zero_right]

theorem coneMixed_nonzero (m : Marking) {e : ℍ} (he : e.re = 0) (ht : coneAxis m e ≠ 0) :
    Integrable (coneMixed m e) windowHaar ∧
    (∫ x, coneMixed m e x ∂windowHaar) = -2 * Real.pi^2 * m.scale.a^4 * coneAxis m e := by
  obtain ⟨z,hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (isCompact_closedBall (0:C2) (2*m.scale.S+1)).ne_univ
  have p := cone_outside m hz
  have a := cancelled_sum m he (lt_trans (mul_pos (by norm_num) m.scale.hS) p)
  rw [coneMixed_outside m e p,show coneDefect m z = 0 by
    rw [coneDefect,density_one_outer m.scale.hS p.le,sub_self]] at a
  let f (s : Bool) (x : C2) := formPf (bundled (cancelled m e s) x) -
      formPf (bundled (cancelled m e s) z)
  have i (s) : Integrable (f s) windowHaar ∧ (∫ x, f s x ∂windowHaar) = 0 :=
    cancelled_integral m he s p
  have j : Integrable (coneDefect m) windowHaar := by
    by_contra hn
    have r := integral_undef hn
    rw [coneDefect_integral] at r
    have h := m.scale.ha
    exact (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)) r
  let t := coneAxis m e
  have eq : coneMixed m e =ᵐ[windowHaar] fun x =>
      4*t * coneDefect m x - t⁻¹ * (f false x + f true x) := by
    have hn : ∀ᵐ x ∂windowHaar, x ≠ (0:C2) := by simp [ae_iff]
    filter_upwards [hn] with x hx
    have r := cancelled_sum m he (flatNorm_positive hx)
    unfold t f
    field_simp
    linarith
  have k : Integrable (fun x => f false x + f true x) windowHaar := (i false).1.add (i true).1
  refine ⟨((j.const_mul (4*t)).sub (k.const_mul t⁻¹)).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub (j.const_mul _) (k.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (i false).1 (i true).1,
    (i false).2,(i true).2,coneDefect_integral]
  unfold t
  ring

theorem coneMixed_add (m : Marking) (e r : ℍ) {x : C2} (hx : 0 < flatNorm x) :
    coneMixed m (e+r) x = coneMixed m e x + coneMixed m r x := by
  have a : bundled (markedLift m (e+r)) x =
      bundled (markedLift m e) x + bundled (markedLift m r) x := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,ContinuousAlternatingMap.add_apply,
      bundled_apply (markedLift_exact m _ hx),bundled_apply (markedLift_exact m _ hx),
      bundled_apply (markedLift_exact m _ hx)]
    simp only [markedLift,markedCone,cone,mul_add,add_mul,Quaternion.imI_add,
      Quaternion.imJ_add,Quaternion.imK_add]
    ring
  unfold coneMixed
  rw [a,cross_commute,←crossFunctional_apply,map_add,crossFunctional_apply,
    crossFunctional_apply,cross_commute,cross_commute (bundled (markedLift m r) x)]

theorem coneMixed_integral (m : Marking) {e : ℍ} (he : e.re = 0) :
    Integrable (coneMixed m e) windowHaar ∧
    (∫ x, coneMixed m e x ∂windowHaar) = -2 * Real.pi^2 * m.scale.a^4 * coneAxis m e := by
  by_cases ht : coneAxis m e ≠ 0
  · exact coneMixed_nonzero m he ht
  push Not at ht
  let r := m.rotation * component 0 * star m.rotation
  have hr : r.re = 0 := by
    simpa only [star_star] using pure_conjugate (star m.rotation) (e:=component 0) rfl
  have ar : coneAxis m r = 1 := by
    unfold coneAxis r
    simp only [←mul_assoc,Quaternion.star_mul_self,m.unit]
    simp [mul_assoc,Quaternion.star_mul_self,m.unit,component,imaginary]
  have ab : coneAxis m (e+r) = 1 := by
    rw [show coneAxis m (e+r) = coneAxis m e + coneAxis m r by
      simp [coneAxis,mul_add,add_mul],ht,ar,zero_add]
  obtain ⟨i,h⟩ := coneMixed_nonzero m (e:=e+r) (by simp [he,hr]) (by rw [ab];norm_num)
  obtain ⟨j,k⟩ := coneMixed_nonzero m hr (by rw [ar];norm_num)
  have eq : coneMixed m e =ᵐ[windowHaar] coneMixed m (e+r) - coneMixed m r := by
    have hn : ∀ᵐ x ∂windowHaar, x ≠ (0:C2) := by simp [ae_iff]
    filter_upwards [hn] with x hx
    rw [Pi.sub_apply,coneMixed_add m e r (flatNorm_positive hx),add_sub_cancel_right]
  refine ⟨(i.sub j).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub' i j,h,k,ab,ar,ht,sub_self,mul_zero]

end Ricci5.Kummer.Forms.IndependentMarking
