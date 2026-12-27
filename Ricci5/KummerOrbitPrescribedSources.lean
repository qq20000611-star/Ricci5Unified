import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCapRows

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


theorem prescribed_cap_sources {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ V r : ℝ, 0 ≤ V ∧ 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r,
    R^8 ∈ Ioc (0:ℝ) coreRadius ∧ ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∀ u ∈ ball (0:Labels) (c/8),
    ∀ (M : IndependentMarking) {s : Tip → Bool},
      let v := preimageShift (R^8) p u
      let l := relativePeriod (R^8) p v
      M.Realizes l s → M.densityClose →
      ∀ {A : Mat}, A * intersection l * Aᵀ = 1 → M.CapSources A (R^8) V := by
  have hp : 0 < shiftFactor c C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨V,vp,src⟩ := shell_source hp
  obtain ⟨ε,ep,strip⟩ := prescribed_scale_strip hc hC
  refine ⟨V,min ε (min coreRadius (coreFactor c)),vp,lt_min ep
    (lt_min (by core_bound) (coreFactor_pos hc)),?_⟩
  intro R hr
  have rp := hr.1
  obtain ⟨re,rest⟩ := lt_min_iff.mp hr.2
  obtain ⟨rc,rf⟩ := lt_min_iff.mp rest
  have ru : R ≤ 1 := rc.le.trans core_le_one
  have ra : R^8 ≤ R := pow_le_of_le_one rp.le ru (by decide)
  have ha : R^8 ∈ Ioc (0:ℝ) coreRadius := ⟨by positivity,ra.trans rc.le⟩
  refine ⟨ha,?_⟩
  intro p band u hu M s v l h det A hn b side inst q
  obtain ⟨le,lo⟩ := strip R rp (ra.trans_lt re) p band u hu M s h b
  have sh : (R^8)^2 ≤ (M.tip b).scale.S := by
    apply le_of_sq_le_sq _ (M.tip b).scale.hS.le
    rw [←pow_mul,←pow_mul]
    refine le_trans ?_ lo
    have z : R^(8*2*2) = R^(8*2*2-4) * R^4 := by rw [←pow_add]
    rw [z]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one rp.le ru (by decide : (8*2*2-4:ℕ) ≠ 0)).trans rf.le) (by positivity)
  exact src M h det hn ha b side q le sh

end Ricci5.Kummer.Forms.IndependentMarking
