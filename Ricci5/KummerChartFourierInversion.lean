import Ricci5.KummerChartFourierDecay

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Fourier inversion tested against compactly supported smooth functions
works for an L¹ input without continuity at any preassigned point. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped FourierTransform RealInnerProductSpace
open Real

theorem chartFourier_flip {f g : Space → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ Space)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [flip_innerₗ] at h
  exact h

theorem chartFourierInv_flip {f g : Space → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕⁻ f ξ * g ξ) = ∫ x, f x * 𝓕⁻ g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:= -innerₗ Space)
    Real.continuous_fourierChar (by exact continuous_inner.neg) hf hg
  have e : (-innerₗ Space).flip = -innerₗ Space := by
    ext x y
    simp [real_inner_comm]
  rw [e] at h
  exact h

theorem chartFourier_ae_inverse {f : Space → ℂ} (hf : Integrable f)
    (hi : Integrable (𝓕 f)) : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have cf : Continuous (𝓕⁻ (𝓕 f)) := by
    have c : Continuous (𝓕 (𝓕 f)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
    rw [show 𝓕⁻ (𝓕 f) = (fun x => 𝓕 (𝓕 f) (-x)) from
      funext (Real.fourierInv_eq_fourier_neg _)]
    exact c.comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq cf.locallyIntegrable hf.locallyIntegrable
  intro φ hs hc
  let ψ : Wave := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  simp only [Complex.real_smul]
  change (∫ x, ψ x * 𝓕⁻ (𝓕 f) x) = ∫ x, ψ x * f x
  rw [←chartFourierInv_flip ψ.integrable hi,
    ←SchwartzMap.fourierInv_coe,←chartFourier_flip (𝓕⁻ ψ).integrable hf]
  change (∫ x, (𝓕 (𝓕⁻ ψ)) x * f x) = _
  rw [FourierTransform.fourier_fourierInv_eq]

theorem chart_smooth_representative {f : C2 → ℝ} (hc : HasCompactSupport f)
    (ho : ∀ n, ChartOrder n f) :
    ∃ u : C2 → ℝ, ContDiff ℝ ∞ u ∧ u =ᵐ[windowHaar] f := by
  let F := 𝓕 (chartLift f)
  have hi : Integrable (chartLift f) := chartLift_integrable (ho 0).mem hc
  have cf : Continuous F := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have it : Integrable F := by
    apply (integrable_norm_iff cf.aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using chartFourier_moment ho hc 0
  have sm : ContDiff ℝ ∞ (𝓕 F) :=
    Real.contDiff_fourier (fun m _ => chartFourier_moment ho hc m)
  have sinv : ContDiff ℝ ∞ (𝓕⁻ F) := by
    rw [show 𝓕⁻ F = (fun x => 𝓕 F (-x)) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact sm.comp contDiff_id.neg
  refine ⟨Complex.reCLM ∘ ((𝓕⁻ F) ∘ waveWindow.symm),
    Complex.reCLM.contDiff.comp (sinv.comp waveWindow.symm.contDiff),?_⟩
  have hm : MeasurePreserving waveWindow.symm windowHaar volume :=
    MeasurePreserving.symm waveWindow.toHomeomorph.toMeasurableEquiv waveWindow_measure
  filter_upwards [hm.quasiMeasurePreserving.ae (chartFourier_ae_inverse hi it)] with x hx
  change (𝓕⁻ F (waveWindow.symm x)).re = f x
  change 𝓕⁻ F (waveWindow.symm x) = chartLift f (waveWindow.symm x) at hx
  simp [hx,chartLift]

end Ricci5.Kummer.Forms.IndependentMarking
