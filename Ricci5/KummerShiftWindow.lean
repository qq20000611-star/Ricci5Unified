import Ricci5.KummerShiftCut

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A Stokes window with the enlarged scale and the slope truncation. The lost constant multiplies only the unweighted energy. -/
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


def shiftedFlux (M : IndependentMarking) (k A R : ℝ) (β : SmoothPotentialTriple) :=
  ∫ y, M.tripleFlux (shiftedCut k A R) β y ∂flatMeasure

variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R B L k D : ℝ} {β : SmoothPotentialTriple}

theorem shifted_negative_compare (h : M.Realizes p s) (hr : 0 < R) (hd : 1 ≤ D)
    (β : SmoothPotentialTriple) :
    M.criticalNegative (R^8) β ≤ D^(3/2:ℝ) * M.criticalNegative (D*R^8) β := by
  have dp : 0 < D := by linarith
  have cp := M.negative_continuous h β
  have i (a : ℝ) (ha : 0 < a) :=
    ((criticalWeight_cont ha).mul cp).integrable_of_hasCompactSupport
      (μ := flatMeasure) (HasCompactSupport.of_compactSpace _)
  unfold criticalNegative
  rw [← integral_const_mul]
  apply integral_mono (i _ (pow_pos hr _)) ((i _ (by positivity)).const_mul _)
  intro y
  simp only [Pi.mul_apply, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_sandwich hd (pow_pos hr _) y).2
    (Finset.sum_nonneg (fun _ _ => (M.energy_signs h _ _).2))

theorem shifted_window (h : M.Realizes p s) (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k (D*R^8) R))
    (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2) :
    M.criticalNegative (D*R^8) β ≤ M.shiftedFlux k (D*R^8) R β +
      (B+2*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 := by
  let A := D*R^8
  let f := shiftedCut k A R
  have dp : 0 < D := by linarith
  have ap : 0 < A := by unfold A; positivity
  have lp := clipLevel_pos hk hr
  have cp : Continuous (M.positiveTotal β) :=
    continuous_finsetSum _ fun i _ => M.positiveEnergy_continuous h (β.property i)
  have cn := M.negative_continuous h β
  have pn (y) : 0 ≤ M.positiveTotal β y := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).1
  have nn (y) : 0 ≤ M.negativeTotal β y := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).2
  have ip := (weighted_test_le sm.continuous cp hr pn (fun y =>
    (shifted_bounds hk ap hr y).2.1.trans (weight_sandwich hd (pow_pos hr _) y).1)).trans pos
  have eq := M.local_balance h sm β
  have rem (y) : criticalWeight A y * M.negativeTotal β y ≤
      f y * M.negativeTotal β y + (2 * clipLevel k R) * M.tripleEnergy (β.val-originTriple.val) y := by
    have b : M.negativeTotal β y ≤ M.tripleEnergy (β.val-originTriple.val) y := by
      rw [show originTriple.val = 0 from rfl,sub_zero]
      exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (M.energy_signs h _ _).1
    apply (mul_le_mul_of_nonneg_right (shifted_bounds hk ap hr y).2.2 (nn y)).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by positivity))
  have i₀ := ((criticalWeight_cont ap).mul cn).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have i₁ := (sm.continuous.mul cn).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have i₂ := (M.energyGap_integrable h β originTriple).const_mul (2*clipLevel k R)
  have bound := integral_mono i₀ (i₁.add i₂) rem
  have sum := integral_add i₁ i₂
  simp only [Pi.add_apply,Pi.mul_apply,integral_const_mul] at sum bound
  rw [sum,eq] at bound
  unfold energyGap at base
  unfold criticalNegative shiftedFlux
  dsimp only [A] at bound
  linarith only [bound,ip,mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ 2*clipLevel k R),
    congrArg (L * ·) (clipLevel_energy hk hr)]

end Ricci5.Kummer.Forms.IndependentMarking
