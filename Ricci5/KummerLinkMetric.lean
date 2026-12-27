import Ricci5.KummerLinkEstimate
import Ricci5.EguchiHanson

/-! Comparison with the Eguchi–Hanson tangential energy including four-dimensional volume per dr. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def tangential (a r : ℝ) (u : Form) (z : Angle) :=
  (2/r) * (((exterior u 0 z ^ 2 + sin z.1 ^ 2 * exterior u 1 z ^ 2) / profile a r +
    (exterior u 2 z + cos z.1 * exterior u 1 z)^2) / sin z.1)

theorem coframe (a r : ℝ) (ha : 0 < a) (hr : a < r) (u : Form) (z : Angle)
    (hz : 0 < sin z.1) :
    let g := weights a ![r,z.1,z.2.1,z.2.2]
    tangential a r u z = (r^3 * sin z.1 / 8) *
      (exterior u 0 z ^ 2 / (g 2 * g 3) + exterior u 1 z ^ 2 / (g 3 * g 1) +
        (exterior u 2 z + cos z.1 * exterior u 1 z)^2 / (g 1 * g 2)) := by
  have h := profile_pos ha hr
  have h0 := ha.trans hr
  change tangential a r u z = (r^3 * sin z.1 / 8) *
      (exterior u 0 z ^ 2 / (angular r * sin z.1 ^ 2 * (angular r * profile a r)) +
      exterior u 1 z ^ 2 / (angular r * profile a r * angular r) +
      (exterior u 2 z + cos z.1 * exterior u 1 z)^2 /
        (angular r * (angular r * sin z.1 ^ 2)))
  unfold tangential angular
  field_simp
  ring

theorem metric_bounds {a r : ℝ} (ha : 0 < a) (hr : a < r) (u : Form)
    (z : Angle) (hz : z ∈ box) :
    (2/r) * density u z ≤ tangential a r u z ∧
      tangential a r u z ≤ (2/r) * (profile a r)⁻¹ * density u z := by
  have hp := profile_pos ha hr
  have h1 : profile a r ≤ 1 := sub_le_self _ (by positivity)
  have h0 := ha.trans hr
  have hs := sin_nonneg_of_nonneg_of_le_pi hz.1.1 hz.1.2
  let x := exterior u 0 z ^ 2 + sin z.1 ^ 2 * exterior u 1 z ^ 2
  let y := (exterior u 2 z + cos z.1 * exterior u 1 z)^2
  have e (v : ℝ) (hv : 0 ≤ v) : v ≤ v / profile a r :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hv h1)
  constructor
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add_left (e x (by unfold x; positivity)) y) hs) (by positivity)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold density
    rw [← mul_div_assoc, ← div_eq_inv_mul, add_div x y (profile a r)]
    exact div_le_div_of_nonneg_right (add_le_add_right (e y (sq_nonneg _)) _) hs

theorem metric_int {a r : ℝ} (ha : 0 < a) (hr : a < r) (u : Form)
    (hc : ∀ i, ContinuousOn (exterior u i) box) (hi : IntegrableOn (density u) box) :
    IntegrableOn (tangential a r u) box := by
  have h0 := ha.trans hr
  have h (i) := (hc i).aestronglyMeasurable (μ := volume) measurable_box
  have hm : AEStronglyMeasurable (tangential a r u) (volume.restrict box) := by
    have d (i) := (h i).aemeasurable
    unfold tangential
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  apply (hi.const_mul (2/r * (profile a r)⁻¹)).mono_nonneg hm
  · filter_upwards [ae_restrict_mem measurable_box] with z hz
    exact (mul_nonneg (by positivity) (density_pos u z.1 hz.1 z.2)).trans
      (metric_bounds ha hr u z hz).1
  · filter_upwards [ae_restrict_mem measurable_box] with z hz
    exact (metric_bounds ha hr u z hz).2


end Ricci5.EguchiHanson.Link.Mode
