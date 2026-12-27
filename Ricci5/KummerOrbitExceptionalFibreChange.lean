import Ricci5.KummerOrbitExceptionalFibreRate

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


open private complex_det_area from Ricci5.KummerMarkingJacobian

theorem affine_real_det {x : C2} (h : x.1 ≠ 0) :
    (fderiv ℝ affineChange x).toLinearMap.det = 1 := by
  have hd := (affineChange_analytic h).differentiableAt (by simp)
  rw [hd.fderiv_restrictScalars ℝ]
  change ((fderiv ℂ affineChange x).toLinearMap.restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,complex_det_area,change_area h]
  simp [area]

theorem affine_integral (f : C2 → ℝ) :
    (∫ x, f (affineChange x) ∂windowHaar) = ∫ x, f x ∂windowHaar := by
  let S := {x : C2 | x.1 ≠ 0}
  have ms : MeasurableSet S := (isClosed_eq continuous_fst continuous_const).isOpen_compl.measurableSet
  have ae : ∀ᵐ x ∂windowHaar, x ∈ S := axes_null.mono fun _ h => h.1
  have inv : ∀ {x}, x ∈ S → affineChange (affineChange x) = x := fun h => affineChange_twice h
  have inj : InjOn affineChange S := fun x hx y hy e => by rw [←inv hx,e,inv hy]
  have im : affineChange '' S = S := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩;exact inv_ne_zero hy,
      fun hx => ⟨affineChange x,inv_ne_zero hx,inv hx⟩⟩
  have dif : ∀ x ∈ S, HasFDerivWithinAt affineChange (fderiv ℝ affineChange x) S x :=
    fun _ h => (((affineChange_analytic h).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have e := integral_image_eq_integral_abs_det_fderiv_smul windowHaar ms dif inj f
  rw [im,Measure.restrict_eq_self_of_ae_mem ae] at e
  rw [e]
  apply integral_congr_ae
  filter_upwards [ae] with x hx
  rw [show (fderiv ℝ affineChange x).det = 1 from affine_real_det hx,abs_one,one_smul]

def CapCompatible (U V : C2 → Two) : Prop :=
  ∀ x : C2, x.1 ≠ 0 → radiusSq x < coreRadius^2 → ∀ v w,
    U x ![v,w] = V (affineChange x) ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w]

theorem fibre_change (t : ℝ) (x : C2) :
    affineChange (fibreMap t x) = fibreMap t (affineChange x) := by
  obtain ⟨z,w⟩ := x
  simp [fibreMap,stretchMap,affineChange,Complex.real_smul]
  ring

theorem fibreOne_change {U V : C2 → Two} (h : CapCompatible U V) {t : ℝ} (ht : |t| ≤ 1)
    {x : C2} (hx : x.1 ≠ 0) (r : radiusSq x < coreRadius^2) (v : C2) :
    fibreOne U t x v = fibreOne V t (affineChange x) (fderiv ℝ affineChange x v) := by
  have a : (fibreMap t x).1 ≠ 0 := by simpa [fibreMap,stretchMap] using hx
  have p : radiusSq (fibreMap t x) < coreRadius^2 := by
    rw [fibreMap_radius]
    exact (mul_le_of_le_one_left (radiusSq_nonneg x) ht).trans_lt r
  have d : DifferentiableAt ℝ affineChange (fibreMap t x) :=
    ((affineChange_analytic a).restrict_scalars ℝ).differentiableAt (by simp)
  have k : DifferentiableAt ℝ affineChange x :=
    ((affineChange_analytic hx).restrict_scalars ℝ).differentiableAt (by simp)
  have n : fderiv ℝ affineChange (fibreMap t x) (normalMap x) = normalMap (affineChange x) := by
    have e := d.hasFDerivAt.comp_hasDerivAt t (fibreMap_point t x)
    simp only [Function.comp_def,fibre_change] at e
    exact e.unique (fibreMap_point t (affineChange x))
  have e := congrArg (fun f : C2 → C2 => fderiv ℝ f x v)
    (show affineChange ∘ fibreMap t = fibreMap t ∘ affineChange from funext (fibre_change t))
  rw [fderiv_comp x d (fibreMap t).differentiableAt,
    fderiv_comp x (fibreMap t).differentiableAt k,(fibreMap t).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at e
  have ins (z : C2) : insertion z = insertDir z := rfl
  simp only [fibreOne,ContinuousLinearMap.comp_apply,ins,insertDir_apply,h _ a p,n,e,fibre_change,ContinuousLinearMap.fderiv]

theorem seed_affine_regular (M : IndependentMarking) (b : Tip) (s : Bool) {x : C2}
    (hx : x.1 ≠ 0) (hw : x.2 ≠ 0) (v w : C2) :
    M.exceptionalSeed b (.cap b s) x ![v,w] =
      M.exceptionalSeed b (.cap b (!s)) (affineChange x)
        ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w] := by
  have e (m : IndependentMarking) :
      m.markedTest (component 0) (.cap b s) x ![v,w] =
      m.markedTest (component 0) (.cap b (!s)) (affineChange x)
        ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w] := by
    simp only [markedTest,field,index]
    rw [bundled_apply ((m.tip b).field_exact _ (.cap b s) _),
      bundled_apply ((m.tip b).field_exact _ (.cap b (!s)) _),
      ((affineChange_analytic hx).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    exact (cap_affine_regular (m.tip b).scale (m.tip b).unit (m.tip b).band
      (component 0) b s hx hw v w).symm
  simp only [exceptionalSeed,Pi.smul_apply,Pi.sub_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,e]

end Ricci5.Kummer.Forms.IndependentMarking
