import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Spatial Hölder interpolation and the endpoint time integral in dimension five. -/

noncomputable section
open MeasureTheory Filter Set
namespace Ricci5

/-- The integral version of the L¹–L∞ interpolation for a mass-one, nonnegative
kernel, followed by Hölder against a nonnegative source with finite third moment. -/
theorem kernel_source_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K f : X → ℝ} {H M : ℝ} (hH : 0 ≤ H)
    (hK : Integrable K μ) (hband : ∀ᵐ y ∂μ, 0 ≤ K y ∧ K y ≤ H)
    (hmass : ∫ y, K y ∂μ = 1)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hf3 : Integrable (fun y => f y ^ (3:ℕ)) μ)
    (hmoment : (∫ y, f y ^ (3:ℕ) ∂μ) ≤ M) :
    (∫ y, K y * f y ∂μ) ≤ H ^ (1/3 : ℝ) * M ^ (1/3 : ℝ) := by
  have hmajor : ∀ᵐ y ∂μ, K y ^ (3/2 : ℝ) ≤ H ^ (1/2 : ℝ) * K y := by
    filter_upwards [hband] with y hy
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.rpow_add_of_nonneg hy.1
      (by norm_num) (by norm_num), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.1 hy.2 (by norm_num)) hy.1
  have hKi : Integrable (fun y => K y ^ (3/2 : ℝ)) μ := by
    apply (hK.const_mul (H ^ (1/2 : ℝ))).mono'
      ((Real.continuous_rpow_const (by norm_num : 0 ≤ (3/2 : ℝ))).comp_aestronglyMeasurable
        hK.aestronglyMeasurable)
    filter_upwards [hband, hmajor] with y hy hy'
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
  have hKp : MemLp K (ENNReal.ofReal (3/2 : ℝ)) μ := by
    apply (integrable_norm_rpow_iff hK.aestronglyMeasurable (by norm_num) (by simp)).mp
    rw [ENNReal.toReal_ofReal (by norm_num)]
    apply hKi.congr
    filter_upwards [hband] with y hy
    rw [Real.norm_of_nonneg hy.1]
  have hfp : MemLp f (ENNReal.ofReal (3 : ℝ)) μ := by
    apply (integrable_norm_rpow_iff hf (by norm_num) (by simp)).mp
    rw [ENNReal.toReal_ofReal (by norm_num)]
    apply hf3.congr
    filter_upwards [hf0] with y hy
    rw [Real.norm_of_nonneg hy]
    norm_num
  have hKint : (∫ y, K y ^ (3/2 : ℝ) ∂μ) ≤ H ^ (1/2 : ℝ) := by
    calc
      _ ≤ ∫ y, H ^ (1/2 : ℝ) * K y ∂μ := integral_mono_ae hKi (hK.const_mul _) hmajor
      _ = _ := by rw [integral_const_mul, hmass, mul_one]
  have hKpos : 0 ≤ ∫ y, K y ^ (3/2 : ℝ) ∂μ :=
    integral_nonneg_of_ae (hband.mono fun y hy => Real.rpow_nonneg hy.1 _)
  have hfpos : 0 ≤ ∫ y, f y ^ (3:ℕ) ∂μ :=
    integral_nonneg_of_ae (hf0.mono fun y hy => pow_nonneg hy _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (3/2 : ℝ) 3) (hband.mono fun _ hy => hy.1) hf0 hKp hfp
  norm_num only [show 1 / (3/2 : ℝ) = 2/3 by norm_num, Real.rpow_ofNat] at h
  refine h.trans ?_
  calc
    _ ≤ (H ^ (1/2 : ℝ)) ^ (2/3 : ℝ) * M ^ (1/3 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow hKpos hKint (by norm_num))
        (Real.rpow_le_rpow hfpos hmoment (by norm_num))
        (Real.rpow_nonneg hfpos _) (Real.rpow_nonneg (Real.rpow_nonneg hH _) _)
    _ = _ := by rw [← Real.rpow_mul hH]; norm_num

theorem heat_lag_integrable (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => (t-u) ^ (-(5/6) : ℝ)) volume 0 t := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (-(5/6) : ℝ))
    (a := t) (b := 0)).comp_sub_left t
  simpa only [sub_self, sub_zero] using h

theorem heat_lag_integral (t : ℝ) :
    (∫ u in (0:ℝ)..t, (t-u) ^ (-(5/6) : ℝ)) = 6 * t ^ (1/6 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(5/6) : ℝ)) t,
      sub_self, sub_zero, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- The upper bound uses only times strictly between the initial and evaluation
times, so no value of the heat kernel on the time diagonal is required. -/
theorem duhamel_time_bound {t D : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hi : IntervalIntegrable F volume 0 t)
    (hF : ∀ u ∈ Ioo 0 t, F u ≤ D * (t-u) ^ (-(5/6) : ℝ)) :
    (∫ u in (0:ℝ)..t, F u) ≤ 6 * D * t ^ (1/6 : ℝ) := by
  calc
    _ ≤ ∫ u in (0:ℝ)..t, D * (t-u) ^ (-(5/6) : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo ht hi ((heat_lag_integrable t).const_mul D) hF
    _ = _ := by rw [intervalIntegral.integral_const_mul, heat_lag_integral]; ring

end Ricci5
