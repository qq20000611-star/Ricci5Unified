import Ricci5.KummerPrescribedPositiveControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Integrated errors in units of the local four-volume and the B1 error scale. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


def ScaleGap (M : IndependentMarking) (a B : ℝ) (β α : SmoothPotentialTriple) : Prop :=
  ∀ y, (physicalWeight a y)^2 * M.energyGap β α ≤
    B * (radiusAt a y)^4 * (errorSize a)^2

theorem scaleGap_of_integral (M : IndependentMarking) {a B : ℝ} (ha : 0 < a)
    (hb : 0 ≤ B) {β α : SmoothPotentialTriple}
    (e : M.energyGap β α ≤ B * a^(3/2:ℝ) * (errorSize a)^2) : M.ScaleGap a B β α := by
  intro y
  have rp := ha.trans_le (radius_lower ha y)
  have id : (physicalWeight a y)^2 * (radiusAt a y)^(3/2:ℝ) = (radiusAt a y)^4 := by
    rw [physicalWeight,←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp]
    norm_num
  have r := Real.rpow_le_rpow ha.le (radius_lower ha y) (by norm_num : (0:ℝ) ≤ 3/2)
  have b := e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r hb) (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg (physicalWeight a y))).trans
  rw [←id]
  exact le_of_eq (by ring)

theorem scale_factor (R : ℝ) (hr : 0 < R) :
    gain (R^8)^4 = R^(13/2:ℝ) * (R^8)^(3/2:ℝ) * (errorSize (R^8))^2 ∧
    gain (R^8)^2 * R^60 = R^28 * (R^8)^(3/2:ℝ) * (errorSize (R^8))^2 := by
  unfold gain errorSize
  rw [←Real.rpow_natCast_mul hr.le,←Real.rpow_natCast_mul hr.le,←Real.rpow_natCast_mul hr.le,
    ←Real.rpow_mul_natCast hr.le,←Real.rpow_mul_natCast hr.le,←Real.rpow_mul_natCast hr.le,
    ←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_add_natCast hr.ne',
    ←Real.rpow_natCast R 28,←Real.rpow_add hr,←Real.rpow_add hr]
  norm_num

theorem nonlinear_scale_gap (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {T : SmoothPotentialTriple → SmoothPotentialTriple} {R K : ℝ}
    (hr : 0 < R)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall (R^8) K α) :
    M.ScaleGap (R^8) (4*K^4*R^(13/2:ℝ)) (T α) (T originTriple) := by
  have ap := pow_pos hr 8
  apply M.scaleGap_of_integral ap (by positivity)
  apply (step originTriple α (M.origin_ball h _ _) w).trans
  apply (mul_le_mul_of_nonneg_left (w.integral_le h ap) (by positivity :
    (0:ℝ) ≤ 4*(K*gain (R^8))^2)).trans
  exact le_of_eq (by linear_combination 4*K^4 * (scale_factor R hr).1)

theorem orbit_scale_gap (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose)
    {T : SmoothPotentialTriple → SmoothPotentialTriple} {R K L : ℝ}
    (hr : 0 < R) (hl : 0 ≤ L)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    (small : 4*(K*gain (R^8))^2 ≤ 1/4)
    (base : M.energyGap (T originTriple) originTriple ≤ L*R^60)
    (n m : ℕ) (ball : ∀ k < n+1+m, M.WeightedEnergyBall (R^8) K (T^[k] originTriple)) :
    M.ScaleGap (R^8) ((4*(K*gain (R^8))^2)^n * (16*K^2*L*R^28))
      (T^[n+1+m] originTriple) (T^[n+1] originTriple) := by
  apply M.scaleGap_of_integral (pow_pos hr _) (by positivity)
  apply (M.energy_orbit_tail h det step (by positivity) small originTriple (n+1) m ball).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base (by norm_num))
    (by positivity : (0:ℝ) ≤ (4*(K*gain (R^8))^2)^(n+1))).trans
  rw [pow_succ]
  exact le_of_eq (by linear_combination (4*(K*gain (R^8))^2)^n * 16*K^2*L * (scale_factor R hr).2)

end Ricci5.Kummer.Forms.IndependentMarking
