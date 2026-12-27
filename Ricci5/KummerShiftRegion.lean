import Ricci5.KummerShiftMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! One common multiplier and uniform support in the sixteen exact regions for the true prescribed-period preimages. -/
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


open Metric
open Ricci5.EguchiHanson

def ShiftRegion (M : IndependentMarking) (k A R : ℝ) : Prop :=
  ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R) ∧
  (∀ b, (M.tip b).scale.a ≤ A ∧ k*R^4 ≤ (M.tip b).scale.S^2) ∧
  ∀ (β : SmoothPotentialTriple) (y : Resolved), M.tripleFlux (shiftedCut k A R) β y ≠ 0 →
    ∃ (b : Tip) (side : Bool) (x : affineDomain),
      let P := (M.tip b).scale
      chartParam b side x = y ∧ radiusSq x.val < P.S ∧
      Radial.momentum P.a P.S (radiusSq x.val) = Real.sqrt ((radiusSq x.val)^2+P.a^4) ∧
      Radial.density P.a P.S (radiusSq x.val) = 1 ∧ 0 ≤ A^4 - P.a^4 ∧
      ∀ r : ℝ, r^4 = P.a^4 + (radiusSq x.val)^2 →
        criticalWeight A y = Link.Mode.power (A^4-P.a^4) r ∧
        shiftedCut k A R y = trimPower (clipLevel k R) (A^4-P.a^4) r

theorem prescribed_shift_region {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ ∀ R ∈ Ioo (0:ℝ) t, ∀ p : Labels,
      (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u ∈ ball (0:Labels) (c/8),
      ∀ (M : IndependentMarking) (s : Tip → Bool),
      M.Realizes (relativePeriod (R^8) p (preimageShift (R^8) p u)) s →
      M.ShiftRegion (coreFactor c) (shiftFactor c C * R^8) R := by
  have hk := coreFactor_pos hc
  obtain ⟨ε,ep,strip⟩ := prescribed_scale_strip hc hC
  obtain ⟨r,rp,sm⟩ := shifted_smooth hk
  obtain ⟨t,tp,cover⟩ := small_sublevel_charts (coreFactor c)
  have ev : ∀ᶠ R : ℝ in 𝓝 0, R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨z,zp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨min z (min r t),lt_min zp (lt_min rp tp),?_⟩
  intro R hr p hp u hu M s hm
  obtain ⟨hz,ht⟩ := lt_min_iff.mp hr.2
  obtain ⟨hs,hc'⟩ := lt_min_iff.mp ht
  have he : R^8 < ε := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hz))
  have bd := strip R hr.1 he p hp u hu M s hm
  have dp : 0 < shiftFactor c C := one_pos.trans_le (le_max_left _ _)
  have ap := mul_pos dp (pow_pos hr.1 8)
  refine ⟨sm R ⟨hr.1,hs⟩ _ ap, bd, ?_⟩
  intro β y hn
  have lvl := shifted_flux_level hk ap hr.1 hn
  obtain ⟨b,side,x,rfl⟩ := cover R ⟨hr.1,hc'⟩ _ y lvl
  let P := (M.tip b).scale
  obtain ⟨lt,mo,de⟩ := exact_core_of_level ap P (bd b).2 b side x lvl
  exact ⟨b,side,x,rfl,lt,mo,de, sub_nonneg.mpr (pow_le_pow_left₀ P.ha.le (bd b).1 4),
    fun r h => shifted_chart ap _ _ _ r b side x h⟩

end Ricci5.Kummer.Forms.IndependentMarking
