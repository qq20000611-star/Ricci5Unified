import Ricci5.KummerOrbitExceptionalConeSum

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


theorem signedCone_square (m : Marking) (s : Bool) {x : C2} (hx : 0 < flatNorm x) :
    formPf (bundled (signedCone m s) x) = Radial.density m.scale.a m.scale.S (flatNorm x) := by
  let q := (reorient m s).rotation
  let P := m.scale
  let e := component 0
  let f := twist P.a (star q)
  have u : Quaternion.normSq q = 1 := (reorient m s).unit
  have hu := (Quaternion.normSq_star q).trans u
  have hr : -(1/2:ℝ) ≤ (star q).re := by simpa using (reorient m s).band
  have norm : flatNorm (f x) = flatNorm x := twist_norm P.a hu hr x
  obtain ⟨i,hi⟩ : ∃ i, lead i (f x) ≠ 0 := by
    by_contra! h
    have a : (f x).1 = 0 := h false
    have b : (f x).2 = 0 := h true
    rw [←norm] at hx
    simp [flatNorm,a,b] at hx
  let B := dOne (referenceOne P (.cap 0 i) (star q*e*q)) (encodeFlat i (f x))
  let D := fderiv ℝ (encodeFlat i) (f x)
  let T := fderiv ℝ f x
  have a (v w : C2) : bundled (signedCone m s) x ![v,w] = B ![D (T v),D (T w)] := by
    rw [bundled_apply (signedCone_exact m s hx)]
    exact (encode_form P _ 0 i hi (T v) (T w)).symm
  have b : formPf (bundled (signedCone m s) x) =
      pf (fun v w => B ![v,w]) (D ∘ (T ∘ oriented)) := by
    simp only [formPf,pf,a,Function.comp_apply]
  have c : (star q*e*q).imI^2 = 1 := by
    cases s <;> norm_num [q,e,reorient,component,imaginary]
  have d : Quaternion.normSq e = 1 := by norm_num [e,component,imaginary,Quaternion.normSq_def']
  rw [b,pf_under_map,pf_under_map,show D.toLinearMap.det = 4 from encode_det i hi,
    show T.toLinearMap.det = 1 from twist_det P.ha hu hr x,one_mul]
  unfold B
  rw [rotated_pf P 0 i u (show e.re = 0 from rfl),c,d,capD,(encode_pullbacks i hi).1,norm]
  unfold P
  ring

def coneDefect (m : Marking) (x : C2) := Radial.density m.scale.a m.scale.S (flatNorm x) - 1

theorem coneDefect_integral (m : Marking) :
    (∫ x, coneDefect m x ∂windowHaar) = -(Real.pi^2*m.scale.a^4)/2 := by
  have c : Continuous (coneDefect m) :=
    ((RadialHodge.density_smooth _ m.scale.hS).continuous.comp
      Concentration.flatNorm_continuous).sub continuous_const
  rw [windowHaar,integral_map windowLinear.continuous.aemeasurable c.aestronglyMeasurable]
  have h (x : Hopf.Source) : flatNorm (windowLinear x) = Hopf.mass x := flat_mass x
  simp only [coneDefect,h]
  exact cap_integral m.scale.a m.scale.hS

theorem cone_difference_integral (m : Marking) :
    (∫ x, formPf (bundled (signedCone m false) x - bundled (signedCone m true) x)
      ∂windowHaar) = -2*Real.pi^2*m.scale.a^4 := by
  have i : Integrable (coneDefect m) windowHaar := by
    by_contra hn
    have a := integral_undef hn
    rw [coneDefect_integral] at a
    have h := m.scale.ha
    exact (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)) a
  obtain ⟨j,z⟩ := coneSum_defect m
  have e : (fun x => formPf (bundled (signedCone m false) x - bundled (signedCone m true) x))
      =ᵐ[windowHaar] fun x => 4 * coneDefect m x - (formPf (bundled (coneSum m) x) - 4) := by
    have hn : ∀ᵐ x ∂windowHaar, x ≠ (0:C2) := by simp [ae_iff]
    filter_upwards [hn] with x hx
    have p := flatNorm_positive hx
    rw [signedCone_difference m p,signedCone_square m false p,signedCone_square m true p]
    unfold coneDefect
    ring
  rw [integral_congr_ae e,integral_sub (i.const_mul 4) j,integral_const_mul,coneDefect_integral,z]
  ring

theorem cone_seed_square_integral (M : IndependentMarking) (b : Tip) :
    (∫ x, formPf (M.boltFactor b • (bundled (signedCone (M.tip b) false) x -
      bundled (signedCone (M.tip b) true) x)) ∂windowHaar) = -1/2 := by
  have sc (A : Two) : formPf (M.boltFactor b • A) = (M.boltFactor b)^2 * formPf A := by
    simp only [formPf,pf,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring
  simp_rw [sc]
  rw [integral_const_mul,cone_difference_integral,boltFactor]
  have h := (M.tip b).scale.ha
  field_simp

end Ricci5.Kummer.Forms.IndependentMarking
