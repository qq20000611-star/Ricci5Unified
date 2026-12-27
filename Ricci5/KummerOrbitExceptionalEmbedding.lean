import Ricci5.KummerOrbitExceptionalPlancherel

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

open scoped FourierTransform RealInnerProductSpace
open Real

theorem ChartOrder.lower {n m : ℕ} {f : C2 → ℝ} (h : ChartOrder n f)
    (le : m ≤ n) : ChartOrder m f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.previous

theorem ChartOrder.integrable_moment {n : ℕ} {f : C2 → ℝ}
    (h : ChartOrder (n+3) f) (hc : HasCompactSupport f) (m : ℕ) (le : m ≤ n) :
    Integrable (fun ξ : Space => ‖ξ‖ ^ m * ‖𝓕 (chartLift f) ξ‖) := by
  have cf : Continuous (𝓕 (chartLift f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (chartLift_integrable h.mem hc)
  let w (ξ : Space) := ((1+‖ξ‖)^3)⁻¹
  have mw : MemLp w 2 := by
    have cw : Continuous w := by unfold w; fun_prop (disch:=intro x; positivity)
    apply (memLp_two_iff_integrable_sq cw.aestronglyMeasurable).mpr
    have it : Integrable (fun ξ : Space => (1+‖ξ‖)^(-(6:ℝ))) :=
      integrable_one_add_norm (by norm_num [Space])
    apply it.congr
    filter_upwards with ξ
    unfold w
    rw [Real.rpow_neg (by positivity),show (6:ℝ) = ↑(6:ℕ) by norm_num,
      Real.rpow_natCast,inv_pow,←pow_mul]
  have bd := (h.lower (Nat.add_le_add_right le 3)).weighted_fourier hc
  apply (bd.integrable_mul mw).mono' ((continuous_norm.pow m).mul cf.norm).aestronglyMeasurable
  filter_upwards with ξ
  dsimp only [Pi.mul_apply,Pi.pow_apply,w]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) m) (norm_nonneg _)),pow_add,mul_right_comm _ ((1+‖ξ‖)^3),
    mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_left zero_le_one) m) (norm_nonneg _)

theorem ChartOrder.representative {n : ℕ} {f : C2 → ℝ} (ho : ChartOrder (n+3) f)
    (hc : HasCompactSupport f) :
    ∃ u : C2 → ℝ, ContDiff ℝ n u ∧ u =ᵐ[windowHaar] f := by
  let F := 𝓕 (chartLift f)
  have hi : Integrable (chartLift f) := chartLift_integrable ho.mem hc
  have cf : Continuous F := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have it : Integrable F := by
    apply (integrable_norm_iff cf.aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using ho.integrable_moment hc 0 (Nat.zero_le n)
  have sm : ContDiff ℝ n (𝓕 F) :=
    Real.contDiff_fourier (N:=n) (fun m le => ho.integrable_moment hc m (by exact_mod_cast le))
  have sinv : ContDiff ℝ n (𝓕⁻ F) := by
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
