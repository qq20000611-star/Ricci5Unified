import Ricci5.KummerOrbitScaleFamily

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

set_option synthInstance.maxHeartbeats 500000
local instance instCriticalRowsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R k D : ℝ} {v : OrbitSeq}

def criticalRate (D : ℝ) := 2 + 14 * D^(3/2:ℝ)

def exteriorRate (D k R : ℝ) :=
  32 * D^(3/2:ℝ) * k^(-(3/8):ℝ) * (errorSize (R^8))^2 / R^60

def rowWeight (D k R : ℝ) (y : Resolved) :=
  criticalRate D * criticalWeight (R^8) y + exteriorRate D k R

theorem rowWeight_nonneg (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) (y : Resolved) :
    0 ≤ rowWeight D k R y := by
  have dp := one_pos.trans_le hd
  have hp := criticalWeight_pos (pow_pos hr 8) y
  unfold rowWeight criticalRate exteriorRate
  positivity

theorem rowWeight_cont (D k : ℝ) (hr : 0 < R) : Continuous (rowWeight D k R) :=
  (continuous_const.mul (criticalWeight_cont (pow_pos hr 8))).add continuous_const

theorem critical_row_estimate (h : M.Realizes p s) (det : M.densityClose)
    (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) (reg : M.ShiftRegion k (D*R^8) R)
    (β : SmoothPotentialTriple) :
    M.criticalEnergy (R^8) β ≤
      ∫ y, rowWeight D k R y * M.tripleRowEnergy β.val y ∂flatMeasure := by
  let w := criticalWeight (R^8)
  let f := M.tripleRowEnergy β.val
  let P := ∫ y, w y * f y ∂flatMeasure
  let Q := ∫ y, f y ∂flatMeasure
  let E := errorSize (R^8)^2
  have ep : 0 < E := by unfold E errorSize; positivity
  have ap := pow_pos hr 8
  have wc := criticalWeight_cont ap
  have fc : Continuous f := continuous_finsetSum _ fun j _ => M.rowEnergy_cont (β.property j)
  have fi : Integrable f flatMeasure :=
    fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have wi : Integrable (fun y => w y * f y) flatMeasure :=
    (wc.mul fc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos : (∫ y, w y * M.positiveTotal β y ∂flatMeasure) ≤ 2 * P := by
    have c : Continuous (M.positiveTotal β) :=
      continuous_finsetSum _ fun j _ => M.positiveEnergy_continuous h (β.property j)
    unfold P
    rw [←integral_const_mul]
    apply integral_mono ((wc.mul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (wi.const_mul 2)
    intro y
    change w y * M.positiveTotal β y ≤ 2 * (w y * f y)
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (criticalWeight_pos ap y).le
    unfold positiveTotal f tripleRowEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      simpa only [show (1:ℝ)+2*(1/2)=2 by norm_num] using (M.energy_window h (β.val j) y (det y) le_rfl).2
  have base : M.energyGap β originTriple ≤ 4*Q := by
    have t := M.energyGap_le_rows h det β originTriple
    rw [show originTriple.val = 0 from rfl,sub_zero] at t
    exact t
  have b := round_absorption h hr hk hd reg (β:=β) (L:=4*Q/R^60) (B:=2*P/E)
    (by rwa [div_mul_cancel₀ _ (by positivity : R^60 ≠ 0)])
    (by change _ ≤ 2*P/E*E; rwa [div_mul_cancel₀ _ ep.ne']) (M.actual_angular h β)
  rw [M.critical_split h ap]
  apply (add_le_add pos b.2).trans
  have rhs : (∫ y, rowWeight D k R y * f y ∂flatMeasure) =
      criticalRate D * P + exteriorRate D k R * Q := by
    simp only [rowWeight,add_mul,mul_assoc]
    rw [integral_add (wi.const_mul _) (fi.const_mul _),integral_const_mul,integral_const_mul]
  rw [rhs]
  change 2*P + shiftBudget D k (2*P/E) (4*Q/R^60) * E ≤ _
  unfold criticalRate exteriorRate shiftBudget
  change _ ≤ _ + 32 * D^(3/2:ℝ) * k^(-(3/8):ℝ) * E / R^60 * Q
  exact le_of_eq (by field_simp;ring)

end Ricci5.Kummer.Forms.IndependentMarking
