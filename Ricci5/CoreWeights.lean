import Ricci5.CapScales

/-! Core-scale consequences of the compact elliptic gluing bound and the
weighted inner parabolic bound, including a separate moving reference scale. -/

noncomputable section
open Filter Topology
namespace Ricci5

def compactCoreWeight (a s : ℝ) : ℝ := a ^ (117/32 : ℝ) / s ^ (5/4 : ℝ)
def innerCoreWeight (a₀ L s : ℝ) : ℝ :=
  a₀ ^ (8/5 : ℝ) / L^2 * (a₀/s) ^ (2/5 : ℝ)

theorem compactCoreWeight_le {a s D : ℝ} (ha : 0 < a) (hs : 0 < s) (has : a ≤ D*s) :
    compactCoreWeight a s ≤ a ^ (77/32 : ℝ) * D ^ (5/4 : ℝ) := by
  have hpow : a ^ (117/32 : ℝ) = a ^ (77/32 : ℝ) * a ^ (5/4 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  rw [compactCoreWeight, hpow, mul_div_assoc, ← Real.div_rpow ha.le hs.le]
  gcongr
  exact (div_le_iff₀ hs).mpr has

theorem innerCoreWeight_le {a a₀ s L D : ℝ} (ha : 0 < a) (href : 0 < a₀) (hs : 0 < s)
    (hD : 0 < D) (hscale : a₀ ≤ D*a) (has : a ≤ D*s) :
    innerCoreWeight a₀ L s ≤ (D ^ (8/5 : ℝ) * (D^2) ^ (2/5 : ℝ)) * (a ^ (8/5 : ℝ) / L^2) := by
  have hr : a₀/s ≤ D^2 := (div_le_iff₀ hs).mpr <|
    calc a₀ ≤ D*a := hscale
         _ ≤ D*(D*s) := by gcongr
         _ = D^2*s := by ring
  have hp := Real.rpow_le_rpow href.le hscale (by norm_num : 0 ≤ (8/5:ℝ))
  rw [Real.mul_rpow hD.le ha.le] at hp
  unfold innerCoreWeight
  calc
    _ ≤ (D ^ (8/5:ℝ) * a ^ (8/5:ℝ)) / L^2 * (D^2) ^ (2/5:ℝ) :=
      mul_le_mul (div_le_div_of_nonneg_right hp (sq_nonneg L))
        (Real.rpow_le_rpow (div_nonneg href.le hs.le) hr (by norm_num))
        (Real.rpow_nonneg (div_nonneg href.le hs.le) _) (by positivity)
    _ = _ := by ring

/-- At the sample in the central cap, s is comparable to a and the
reference radius need only be bounded above by a fixed multiple of a. -/
structure CoreRadii {ι : Type*} (l : Filter ι) (a : ι → ℝ) where
  reference : ι → ℝ
  chartRadius : ι → ℝ
  comparison : ℝ
  comparison_pos : 0 < comparison
  reference_pos : ∀ᶠ t in l, 0 < reference t
  chart_pos : ∀ᶠ t in l, 0 < chartRadius t
  reference_le : ∀ᶠ t in l, reference t ≤ comparison*a t
  scale_le : ∀ᶠ t in l, a t ≤ comparison*chartRadius t
  chart_le : ∀ᶠ t in l, chartRadius t ≤ comparison*a t

namespace CoreRadii
variable {ι : Type*} {l : Filter ι} {a h₁₁ h₂₂ h₁₂ : ι → ℝ}
  (r : CoreRadii l a) (ax : CapScaleEstimates l a h₁₁ h₂₂ h₁₂)

private theorem pos_power_zero {v : ι → ℝ} (hv : Tendsto v l (𝓝 0)) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t => (v t)^w) l (𝓝 0) := by
  simpa only [Real.zero_rpow hw.ne',Function.comp_def] using ((Real.continuous_rpow_const hw.le).tendsto 0).comp hv

include ax in
theorem compact_error_zero :
    Tendsto (fun t => compactCoreWeight (a t) (r.chartRadius t)) l (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [ax.scale_pos, r.chart_pos] with t ha hs
    exact div_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hs.le _)
  · filter_upwards [ax.scale_pos, r.chart_pos, r.scale_le] with t ha hs has
    exact compactCoreWeight_le ha hs has
  · simpa using (pos_power_zero ax.radius_zero (by norm_num : 0 < (77/32:ℝ))).mul_const
      (r.comparison ^ (5/4:ℝ))

theorem horizontal_error_zero (ε : ℝ) :
    Tendsto (fun t => ε*(r.chartRadius t)^2 +
      innerCoreWeight (r.reference t) (ax.slow t) (r.chartRadius t)) l (𝓝 0) := by
  have hs : Tendsto r.chartRadius l (𝓝 0) :=
    squeeze_zero' (r.chart_pos.mono fun _ h => h.le) r.chart_le
      (by simpa using ax.radius_zero.const_mul r.comparison)
  have hL : ∀ᶠ t in l, 0 < ax.slow t := by
    filter_upwards [ax.weight_pos, ax.slow_bound] with t hw h
    exact lt_of_lt_of_le (mul_pos ax.slowConstant_pos (sq_pos_of_pos hw)) h
  have hp : Tendsto (fun t => (a t) ^ (8/5:ℝ)/(ax.slow t)^2) l (𝓝 0) := by
    apply squeeze_zero' _ _ ax.normal_error_zero
    · exact ax.scale_pos.mono fun _ ha => div_nonneg (Real.rpow_nonneg ha.le _) (sq_nonneg _)
    · filter_upwards [ax.scale_pos, hL] with t ha h
      unfold capNormalError
      linarith [div_nonneg ha.le h.le, sq_nonneg (a t)]
  have hi : Tendsto (fun t => innerCoreWeight (r.reference t) (ax.slow t) (r.chartRadius t)) l (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [r.reference_pos, r.chart_pos] with t hr hc
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hr.le _) (sq_nonneg _))
        (Real.rpow_nonneg (div_nonneg hr.le hc.le) _)
    · filter_upwards [ax.scale_pos, r.reference_pos, r.chart_pos, r.reference_le, r.scale_le] with t ha hr hc h h'
      exact innerCoreWeight_le ha hr hc r.comparison_pos h h'
    · simpa using hp.const_mul (r.comparison ^ (8/5:ℝ) * (r.comparison^2) ^ (2/5:ℝ))
  simpa using ((hs.pow 2).const_mul ε).add hi

end CoreRadii
end Ricci5
