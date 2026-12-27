import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShiftScales
import Ricci5.KummerSlopeCut

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Increase the common length before weighting. The scalar truncation is identically zero outside a controlled fourth-power level. -/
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


def clipLevel (k R : ℝ) := (k*R^4)^(-(3/8):ℝ)

def shiftedCut (k A R : ℝ) (y : Resolved) :=
  Radial.slopeCut (clipLevel k R) (criticalWeight A y)

theorem clipLevel_pos {k R : ℝ} (hk : 0 < k) (hr : 0 < R) : 0 < clipLevel k R :=
  Real.rpow_pos_of_pos (by positivity) _

theorem clipLevel_energy {k R : ℝ} (hk : 0 < k) (hr : 0 < R) :
    clipLevel k R * R^60 = k^(-(3/8):ℝ) * (errorSize (R^8))^2 := by
  rw [clipLevel, Real.mul_rpow hk.le (by positivity), mul_assoc, errorSize,
    ← Real.rpow_natCast_mul hr.le, ← Real.rpow_natCast_mul hr.le,
    ← Real.rpow_mul_natCast hr.le, ← Real.rpow_add_natCast hr.ne']
  norm_num

theorem critical_formula {a : ℝ} (ha : 0 < a) (y : Resolved) :
    criticalWeight a y = fourth a y^(-(3/8):ℝ) := by
  rw [criticalWeight, radius_pow ha]
  norm_num

theorem weight_sandwich {D a : ℝ} (hd : 1 ≤ D) (ha : 0 < a) (y : Resolved) :
    criticalWeight (D*a) y ≤ criticalWeight a y ∧
    criticalWeight a y ≤ D^(3/2:ℝ) * criticalWeight (D*a) y := by
  have dp : 0 < D := by linarith
  have rp := mul_pos dp ha
  rw [critical_formula ha, critical_formula rp]
  constructor
  · exact Real.rpow_le_rpow_of_nonpos (fourth_pos ha _)
      (add_le_add (pow_le_pow_left₀ ha.le (le_mul_of_one_le_left ha.le hd) 4) le_rfl) (by norm_num)
  have he : fourth (D*a) y ≤ D^4 * fourth a y := by
    rw [fourth, fourth, mul_pow, mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hd))
  have b := Real.rpow_le_rpow_of_nonpos (fourth_pos rp y) he (by norm_num : (-(3/8):ℝ) ≤ 0)
  apply le_trans _ (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg dp.le (3/2:ℝ)))
  rw [Real.mul_rpow (by positivity) (fourth_pos ha _).le, ← Real.rpow_natCast_mul dp.le,
    ← mul_assoc, ← Real.rpow_add dp]
  norm_num

theorem shifted_bounds {k A R : ℝ} (hk : 0 < k) (ha : 0 < A) (hr : 0 < R) (y : Resolved) :
    0 ≤ shiftedCut k A R y ∧ shiftedCut k A R y ≤ criticalWeight A y ∧
    criticalWeight A y ≤ shiftedCut k A R y + 2 * clipLevel k R :=
  Radial.slopeCut_bounds (clipLevel_pos hk hr) (criticalWeight_pos ha y).le

theorem shifted_zero {k A R : ℝ} (hk : 0 < k) (ha : 0 < A) (hr : 0 < R)
    {y : Resolved} (hy : k*R^4 ≤ fourth A y) : shiftedCut k A R y = 0 := by
  apply Radial.slopeCut_vanish (clipLevel_pos hk hr)
  rw [critical_formula ha]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hy (by norm_num)

theorem shifted_smooth {k : ℝ} (hk : 0 < k) :
    ∃ t : ℝ, 0 < t ∧ ∀ R ∈ Ioo (0:ℝ) t, ∀ A : ℝ, 0 < A →
      ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R) := by
  let S := (coreRadius/4)^2
  have fit : 2*S < (coreRadius/2)^2 := by unfold S; core_bound
  obtain ⟨l,_,lp,_,bounds⟩ := outer_fourth_bounds (S:=S) (by unfold S; core_bound)
  have ct : Continuous (fun R : ℝ => k*R^4) := continuous_const.mul (continuous_id.pow 4)
  have ev : ∀ᶠ R in 𝓝 (0:ℝ), k*R^4 < l :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa using lp)
  obtain ⟨t,tp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨t,tp,?_⟩
  intro R hr A ha y
  by_cases hy : y ∈ exterior S
  · apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(exterior_open S).mem_nhds hy] with z hz
    have small : k*R^4 < l := inc (mem_ball_zero_iff.mpr
      (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2))
    apply shifted_zero hk ha hr.1
    exact (small.le.trans (bounds (a := 0) le_rfl zero_le_one z hz).1).trans
      (add_le_add (by simp; positivity : (0:ℝ)^4 ≤ A^4) le_rfl)
  have sm : ContDiffAt ℝ ∞ (fun t : ℝ => t^(-(3/8):ℝ)) (fourth A y) :=
    contDiffAt_id.rpow_const_of_ne (fourth_pos ha y).ne'
  have cf : criticalWeight A = fun z => fourth A z^(-(3/8):ℝ) := funext (critical_formula ha)
  unfold shiftedCut
  rw [cf]
  exact (Radial.slopeCut_smooth _).contMDiff.contMDiffAt.comp y
    (sm.contMDiffAt.comp y (fourth_smooth_inside fit A hy))

end Ricci5.Kummer.Forms.IndependentMarking
