import Ricci5.KummerCriticalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniform cap and exact-model radii on a smaller ball in the prescribed chart. -/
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
open private component_bound from Ricci5.KummerFramingEstimates

theorem mag_sup (p : Period) : ‖p‖ ≤ magnitude p ∧ magnitude p ≤ 2 * ‖p‖ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (show 0 ≤ magnitude p from Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact component_bound _ _
  have e (i) : (p i)^2 ≤ ‖p‖^2 := by
    have h := norm_le_pi_norm p i
    rw [Real.norm_eq_abs] at h
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [magnitude_sq,horizontal_sq]
  nlinarith only [e 0,e 1,e 2,sq_nonneg ‖p‖]

def shiftFactor (c C : ℝ) := max 1 (Real.sqrt ((2*(C+c))/Real.pi))
def coreFactor (c : ℝ) := shellCeiling (c/4) ^ 2

theorem coreFactor_pos {c : ℝ} (hc : 0 < c) : 0 < coreFactor c := by
  unfold coreFactor shellCeiling
  positivity

theorem scale_strip {c C R : ℝ} (hc : 0 < c) (hr : 0 < R) {p v : Labels}
    (hp : ∀ b, magnitude (p b) ∈ Icc c C) (hv : ‖v‖ ≤ c/4)
    {M : IndependentMarking} {s : Tip → Bool}
    (h : M.Realizes (relativePeriod (R^8) p v) s) (b : Tip) :
    (M.tip b).scale.a ≤ shiftFactor c C * R^8 ∧
    coreFactor c * R^4 ≤ (M.tip b).scale.S^2 := by
  have vp := (norm_le_pi_norm v b).trans hv
  have low : c/4 ≤ magnitude (p b + v b) := by
    apply le_trans _ (mag_sup _).1
    have t := norm_sub_le (p b+v b) (v b)
    rw [add_sub_cancel_right] at t
    linarith only [t, vp, (hp b).1, (mag_sup (p b)).2]
  have high : magnitude (p b + v b) ≤ 2*(C+c) := by
    apply (mag_sup _).2.trans
    linarith only [norm_add_le (p b) (v b), vp, (mag_sup (p b)).1, (hp b).2, hc]
  rw [(M.ratios hr h b).1, (M.ratios hr h b).2]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right high Real.pi_pos.le)).trans (le_max_right _ _)) (by positivity)
  · have ls : shellCeiling (c/4) ≤ shellRatio (p b+v b) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right low Real.pi_pos.le)))
    rw [mul_pow, ← pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ls 2) (by positivity)

theorem prescribed_scale_strip {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R^8 < ε → ∀ p : Labels,
    (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u ∈ ball (0:Labels) (c/8),
    ∀ (M : IndependentMarking) (s : Tip → Bool),
    M.Realizes (relativePeriod (R^8) p (preimageShift (R^8) p u)) s → ∀ b,
    (M.tip b).scale.a ≤ shiftFactor c C * R^8 ∧
    coreFactor c * R^4 ≤ (M.tip b).scale.S^2 := by
  obtain ⟨ε,_,ep,_,h⟩ := PeriodChart.shifts (C := C) (by positivity : 0 < c/4)
  refine ⟨ε,ep,?_⟩
  intro R hr he p hp u hu M s hm
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (hp b).2)
  have hv := (h (R^8) ⟨pow_pos hr _,he⟩ p np u (by rwa [show c/4/2 = c/8 by ring])).1
  exact scale_strip hc hr hp (mem_ball_zero_iff.mp hv).le hm

end Ricci5.Kummer.Forms.IndependentMarking
