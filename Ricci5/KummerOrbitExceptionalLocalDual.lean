import Ricci5.KummerOrbitExceptionalFlux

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

theorem affine_integrable {f : C2 → ℝ} (hi : Integrable f windowHaar) :
    Integrable (fun x => f (affineChange x)) windowHaar := by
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
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul windowHaar ms dif inj f
  rw [im,IntegrableOn,IntegrableOn,Measure.restrict_eq_self_of_ae_mem ae] at e
  apply (e.mp hi).congr
  filter_upwards [ae] with x hx
  rw [show (fderiv ℝ affineChange x).det = 1 from affine_real_det hx,abs_one,one_smul]

def capDensity (M : IndependentMarking) (b : Tip) (s : Bool) (U : C2 → Two) (x : C2) :=
  formPfCross (U x) (M.exceptionalSeed b (.cap b s) x)

theorem cap_partition (M : IndependentMarking) (b : Tip) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V)
    (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (hv : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt V x)
    {f g : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f)
    (hg : Continuous g) (cg : HasCompactSupport g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (M.capDensity b s (fibrePull U t)) windowHaar ∧
    (∫ x, M.capDensity b s (fibrePull U t) x ∂windowHaar) =
      (∫ x, M.fibreTest b s U f t x ∂windowHaar) +
      (∫ x, M.fibreTest b (!s) V g t x ∂windowHaar) := by
  have ht' := ht.trans (by norm_num : (1:ℝ) ≤ 2)
  have i := M.fibreTest_integrable b s hu hf cf ht'
  have j := affine_integrable (M.fibreTest_integrable b (!s) hv hg cg ht')
  have e : M.capDensity b s (fibrePull U t) =ᵐ[windowHaar]
      fun x => M.fibreTest b s U f t x + M.fibreTest b (!s) V g t (affineChange x) := by
    filter_upwards [axes_null] with x hx
    by_cases r : radiusSq x ≤ 2*(M.tip b).scale.S
    · have a : (fibreMap t x).1 ≠ 0 := by simpa [fibreMap,stretchMap] using hx.1
      have d := ((affineChange_analytic a).restrict_scalars ℝ).differentiableAt (by simp)
      have k := ((affineChange_analytic hx.1).restrict_scalars ℝ).differentiableAt (by simp)
      have p (v w : C2) : fibrePull U t x ![v,w] = fibrePull V t (affineChange x)
          ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w] := by
        have q := congrArg (fun F : C2 → C2 => fderiv ℝ F x)
          (show affineChange ∘ fibreMap t = fibreMap t ∘ affineChange from funext (fibre_change t))
        rw [fderiv_comp x d (fibreMap t).differentiableAt,
          fderiv_comp x (fibreMap t).differentiableAt k,ContinuousLinearMap.fderiv,
          ContinuousLinearMap.fderiv] at q
        simp only [fibrePull_apply,h _ a (M.fibre_small b r ht'),fibre_change,
          ←ContinuousLinearMap.comp_apply,q]
      have u := cross_transform p (M.seed_affine_regular b s hx.1 hx.2)
      rw [affine_real_det hx.1,one_mul] at u
      unfold capDensity fibreTest
      rw [u,←add_mul,show f x.1 + g (affineChange x).1 = 1 from fg _ hx.1,one_mul]
    have q : 2*(M.tip b).scale.S < radiusSq (affineChange x) := by
      rw [radiusSq_change hx.1]
      exact lt_of_not_ge r
    simp [capDensity,fibreTest,M.exceptional_exterior b s (lt_of_not_ge r),
      M.exceptional_exterior b (!s) q,cross_zero_right]
  refine ⟨(i.add j).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_add i j,affine_integral]



theorem exceptional_local_dual (M : IndependentMarking) (b : Tip) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V)
    (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (hv : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt V x) :
    Integrable (M.capDensity b s U) windowHaar ∧
    (∫ x, M.capDensity b s U x ∂windowHaar) = M.fibreFactor b * ∫ z, boltTrace U z := by
  obtain ⟨f,g,hf,cf,hg,cg,fg⟩ := plane_partition
  have p (t : ℝ) := M.cap_partition b s h hu hv hf.continuous cf hg.continuous cg fg (t:=t)
  obtain ⟨i,e⟩ := p (t:=1) (by norm_num)
  obtain ⟨j,k⟩ := p (t:=0) (by norm_num)
  have a : fibrePull U 1 = U := by
    have id1 (x : C2) : fibreMap 1 x = x := by simp [fibreMap,stretchMap]
    funext x
    ext v
    simp [fibrePull,id1,Function.comp_def]
  rw [a] at i e
  refine ⟨i,?_⟩
  have step := M.fibre_homotopy b s h hu hv (hf.of_le (by simp)) cf (hg.of_le (by simp)) cg fg
  dsimp only at step
  rw [e,step,←k]
  let G := M.capDensity b s (fibrePull U 0)
  have ig : Integrable G ((volume : Measure ℂ).prod volume) := by
    rw [Measure.isAddLeftInvariant_eq_smul ((volume : Measure ℂ).prod volume) windowHaar]
    exact j.smul_measure_nnreal
  rw [Measure.isAddLeftInvariant_eq_smul windowHaar ((volume : Measure ℂ).prod volume),
    integral_smul_nnreal_measure,integral_prod _ ig]
  have r (z : ℂ) : (∫ w : ℂ, M.capDensity b s (fibrePull U 0) (z,w)) =
      boltTrace U z * fibreMass (M.exceptionalSeed b (.cap b false)) 0 := by
    simp only [capDensity,fibrePull_zero_cross,integral_const_mul]
    exact congrArg (boltTrace U z * ·) (M.exceptional_vertical_mass b s z)
  unfold G
  simp_rw [r]
  rw [integral_mul_const,fibreFactor,NNReal.smul_def,smul_eq_mul]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
