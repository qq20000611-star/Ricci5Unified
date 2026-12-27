import Ricci5.KummerExactTripleForcing
import Mathlib.MeasureTheory.Function.Jacobian

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Planar integration by parts and oriented change of chart for the Riemann sphere. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def planeCurl (a : One ℂ ℝ) (z : ℂ) : ℝ := dOne a z ![1,Complex.I]

theorem plane_compact {a : One ℂ ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) :
    Integrable (planeCurl a) ∧ (∫ z, planeCurl a z) = 0 := by
  have dir (v w : ℂ) :
      Integrable (fun z => (fderiv ℝ a z v) w) ∧ (∫ z, (fderiv ℝ a z v) w) = 0 := by
    let g := fun z => a z w
    have sm : ContDiff ℝ ∞ g := ha.clm_apply contDiff_const
    have cg : HasCompactSupport g := ca.mono fun z hz h => hz (by simp [g,h])
    have e : (fun z => (fderiv ℝ a z v) w) = fun z => fderiv ℝ g z v := by
      funext z
      dsimp only [g]
      rw [fderiv_clm_apply (ha.differentiable (by simp) z) (differentiableAt_const _)]
      simp
    rw [e]
    have iv : Integrable (fun z => fderiv ℝ g z v) :=
      ((sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
        (cg.fderiv_apply ℝ v)
    refine ⟨iv,?_⟩
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
      (f:=fun _ => (1:ℝ)) (g:=g) (v:=v) (by simp) (by simpa using iv)
      (by simpa using sm.continuous.integrable_of_hasCompactSupport cg (μ:=volume))
      (fun z _ => differentiableAt_const _) (fun z _ => sm.differentiable (by simp) z)
  have eq : planeCurl a = fun z =>
      (fderiv ℝ a z 1) Complex.I - (fderiv ℝ a z Complex.I) 1 :=
    funext fun z => dOne_apply (ha.differentiable (by simp) z) _ _
  rw [eq]
  obtain ⟨i,h⟩ := dir 1 Complex.I
  obtain ⟨j,k⟩ := dir Complex.I 1
  exact ⟨i.sub j,by rw [integral_sub i j,h,k,sub_zero]⟩

theorem plane_area {a : One ℂ ℝ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (w : ℂ) :
    dOne a z ![w,Complex.I * w] = Complex.normSq w * planeCurl a z := by
  have hw : w = w.re • (1:ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
  have hi : Complex.I * w = (-w.im) • (1:ℂ) + w.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  unfold planeCurl
  rw [dOne_apply ha,dOne_apply ha,hi]
  conv_lhs => rw [hw]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,Complex.normSq_apply]
  simp [Complex.real_smul]
  ring

def invPlane (z : ℂ) := z⁻¹

theorem plane_inv_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ invPlane z :=
  contDiffAt_id.inv hz

theorem plane_inv_area {a : One ℂ ℝ} (ha : ContDiff ℝ ∞ a) {z : ℂ} (hz : z ≠ 0) :
    planeCurl (pullOne invPlane a) z =
      |(fderiv ℝ invPlane z).det| • planeCurl a (invPlane z) := by
  let w := -(z^2)⁻¹
  let L := ContinuousLinearMap.toSpanSingleton ℂ w
  have h : HasFDerivAt invPlane (L.restrictScalars ℝ) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have e : (L.restrictScalars ℝ).det = Complex.normSq w := by
    simp [L,ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  unfold planeCurl
  rw [dOne_pull (plane_inv_smooth hz) ha.contDiffAt,h.fderiv,e,abs_of_nonneg (Complex.normSq_nonneg _)]
  change dOne a (invPlane z) ![(1:ℂ) * w,Complex.I * w] = _
  rw [one_mul]
  exact plane_area (ha.differentiable (by simp) _) w


theorem plane_compact_inv {a : One ℂ ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) :
    Integrable (planeCurl (pullOne invPlane a)) ∧
    (∫ z, planeCurl (pullOne invPlane a) z) = 0 := by
  let s : Set ℂ := {0}ᶜ
  have ms : MeasurableSet s := (measurableSet_singleton _).compl
  have ae : ∀ᵐ z : ℂ, z ∈ s := by simp [s,ae_iff]
  have inj : InjOn invPlane s := inv_injective.injOn
  have im : invPlane '' s = s := by
    ext z
    exact ⟨by rintro ⟨w,hw,rfl⟩; exact inv_ne_zero hw,
      fun h => ⟨z⁻¹,inv_ne_zero h,inv_inv z⟩⟩
  have dif : ∀ z ∈ s, HasFDerivWithinAt invPlane (fderiv ℝ invPlane z) s z :=
    fun z hz => ((plane_inv_smooth hz).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms dif inj (planeCurl a)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume ms dif inj (planeCurl a)
  rw [im,IntegrableOn,IntegrableOn,Measure.restrict_eq_self_of_ae_mem ae] at hi
  rw [im,Measure.restrict_eq_self_of_ae_mem ae] at he
  have eq : planeCurl (pullOne invPlane a) =ᵐ[volume]
      fun z => |(fderiv ℝ invPlane z).det| • planeCurl a (invPlane z) :=
    ae.mono fun _ hz => plane_inv_area ha hz
  obtain ⟨ia,ea⟩ := plane_compact ha ca
  exact ⟨(hi.mp ia).congr eq.symm,(integral_congr_ae eq).trans (he.symm.trans ea)⟩

end Ricci5.Kummer.Forms.IndependentMarking
