import Ricci5.KummerLinkMetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The derivative of the shifted critical power costs at most three quarters of the weighted tangential energy. This estimate excludes the derivative of any outer cutoff. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def power (δ r : ℝ) := (r^4 + δ) ^ (-(3/8) : ℝ)

theorem power_deriv {δ r : ℝ} (hd : 0 ≤ δ) (hr : 0 < r) :
    HasDerivAt (power δ) (-(3/2)*r^3 * power δ r / (r^4+δ)) r := by
  have hp : 0 < r^4+δ := by positivity
  have d := (((hasDerivAt_id' r).pow 4).add_const δ).rpow_const
    (p := (-(3/8):ℝ)) (Or.inl hp.ne')
  apply d.congr_deriv
  unfold power
  simp only [Pi.pow_apply]
  rw [rpow_sub_one hp.ne']
  norm_num
  ring

theorem rate {δ r : ℝ} (hd : 0 ≤ δ) (hr : 0 < r) :
    |deriv (power δ) r| ≤ (3/4) * power δ r * (2/r) := by
  have hp : 0 < r^4+δ := by positivity
  have hw : 0 < power δ r := rpow_pos_of_pos hp _
  rw [(power_deriv hd hr).deriv, abs_of_nonpos (by
    rw [neg_mul, neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity))]
  field_simp
  nlinarith [mul_nonneg hd hw.le]

theorem weighted_link {a r δ : ℝ} (ha : 0 < a) (hr : a < r) (hd : 0 ≤ δ)
    (u : Form) (hc : ∀ i, ContinuousOn (exterior u i) box)
    (hi : IntegrableOn (density u) box)
    (hh : |integral (dot u (exterior u))| ≤ integral (density u)) :
    |deriv (power δ) r * integral (dot u (exterior u))| ≤
      (3/4) * power δ r * integral (tangential a r u) := by
  have h0 := ha.trans hr
  have hp : 0 < power δ r := rpow_pos_of_pos (by positivity) _
  have h : 2/r * integral (density u) ≤ integral (tangential a r u) := by
    unfold integral
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hi.const_mul _) (metric_int ha hr u hc hi)
      measurable_box (fun z hz => (metric_bounds ha hr u z hz).1)
  rw [abs_mul]
  calc
    _ ≤ (3/4) * power δ r * (2/r) * integral (density u) :=
      mul_le_mul (rate hd h0) hh (abs_nonneg _) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)

theorem finite_weighted_link {ι : Type*} (s : Finset ι) (w : ι → Wave)
    (hs : SeriesOK s w) {a r δ : ℝ} (ha : 0 < a) (hr : a < r) (hd : 0 ≤ δ) :
    |deriv (power δ) r * integral (dot (form s w) (exterior (form s w)))| ≤
      (3/4) * power δ r * integral (tangential a r (form s w)) :=
  weighted_link ha hr hd _ (exterior_cont s w) (density_int s w hs) (link_estimate s w hs)


end Ricci5.EguchiHanson.Link.Mode
