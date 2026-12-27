import Ricci5.KummerCriticalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Transfer a single first-step bound to every output from the ball in the critical integral. -/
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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R K : ℝ} {T : SmoothPotentialTriple → SmoothPotentialTriple}

theorem critical_transfer (h : M.Realizes p s) (hr : 0 < R)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall (R^8) K α) :
    M.criticalNegative (R^8) (T α) ≤ 2*M.criticalNegative (R^8) (T originTriple) +
      8*K^4*R^(13/2:ℝ)*(errorSize (R^8))^2 := by
  let a := R^8
  have ap : 0 < a := pow_pos hr 8
  let c := a^(-(3/2):ℝ)
  have cp : 0 < c := Real.rpow_pos_of_pos ap _
  let b := T originTriple
  let d := (T α).val-b.val
  have le : M.energyGap (T α) b ≤ 4*K^4*gain a^4 := by
    apply (step originTriple α (M.origin_ball h _ _) w).trans
    apply (mul_le_mul_of_nonneg_left (w.integral_le h ap)
      (by positivity : (0:ℝ) ≤ 4*(K*gain a)^2)).trans
    exact le_of_eq (by ring)
  have pow : c * gain a^4 = R^(13/2:ℝ)*(errorSize a)^2 := by
    unfold c a
    rw [(scale_factor R hr).1,Real.rpow_neg ap.le]
    change (a^(3/2:ℝ))⁻¹ * (R^(13/2:ℝ) * a^(3/2:ℝ) * (errorSize a)^2) = _
    have nz := (Real.rpow_pos_of_pos ap (3/2:ℝ)).ne'
    field_simp
    rfl
  have ii (v : SmoothPotentialTriple) :
      Integrable (fun y => criticalWeight a y * M.negativeTotal v y) flatMeasure :=
    ((criticalWeight_cont ap).mul (M.negative_continuous h v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have id : Integrable (M.tripleEnergy d) flatMeasure := M.energyGap_integrable h _ _
  have point (y) : criticalWeight a y * M.negativeTotal (T α) y ≤
      2*(criticalWeight a y * M.negativeTotal b y) + (2*c)*M.tripleEnergy d y := by
    have lo : criticalWeight a y ≤ c :=
      Real.rpow_le_rpow_of_nonpos ap (radius_lower ap y) (by norm_num)
    have e : M.negativeTotal (T α) y ≤ 2*M.negativeTotal b y + 2*M.tripleEnergy d y :=
      M.negativeTotal_le_gap h _ _ _
    linarith only [mul_le_mul_of_nonneg_left e (criticalWeight_pos ap y).le,
      mul_le_mul_of_nonneg_right lo (M.tripleEnergy_nonneg h d y)]
  have z := integral_mono (ii (T α)) (((ii b).const_mul 2).add (id.const_mul (2*c))) point
  simp only [Pi.add_apply] at z
  rw [integral_add ((ii b).const_mul 2) (id.const_mul (2*c)),integral_const_mul,integral_const_mul] at z
  apply z.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2*c)).trans
  change 2*c*(4*K^4*gain a^4) ≤ 8*K^4*R^(13/2:ℝ)*(errorSize a)^2
  exact le_of_eq (by linear_combination 8*K^4*pow)

/-- Failure of the pointwise bound must persist on a set of scale volume.
No condition is imposed at points below the threshold. -/
def NegativeSpread (M : IndependentMarking) (a K ν : ℝ) (β : SmoothPotentialTriple) : Prop :=
  ∀ y, (K*errorSize a)^2/2 < (physicalWeight a y)^2*M.negativeTotal β y →
    ∃ U : Set Resolved, MeasurableSet U ∧ ν * (radiusAt a y)^4 ≤ flatMeasure.real U ∧
      ∀ z ∈ U, (K*errorSize a)^2/4 ≤
        (radiusAt a y)^4 * (criticalWeight a z * M.negativeTotal β z)

theorem NegativeSpread.budget {a ν : ℝ} {β : SmoothPotentialTriple}
    (osc : M.NegativeSpread a K ν β) (h : M.Realizes p s) (ha : 0 < a)
    (bd : M.criticalNegative a β < ν*(K*errorSize a)^2/4) : M.NegativeBudget a K β := by
  intro y
  by_contra! bad
  obtain ⟨U,hu,size,lo⟩ := osc y bad
  have i : Integrable (fun z => criticalWeight a z * M.negativeTotal β z) flatMeasure :=
    ((criticalWeight_cont ha).mul (M.negative_continuous h β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have nn (z) : 0 ≤ (radiusAt a y)^4 * (criticalWeight a z * M.negativeTotal β z) :=
    mul_nonneg (by positivity) (mul_nonneg (criticalWeight_pos ha z).le
      (Finset.sum_nonneg fun j _ => (M.energy_signs h _ _).2))
  have ig := i.const_mul ((radiusAt a y)^4)
  have e := (setIntegral_mono_on (integrable_const _).integrableOn ig.integrableOn hu lo).trans
    (setIntegral_le_integral ig (ae_of_all _ nn))
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at e
  have rp := ha.trans_le (radius_lower ha y)
  unfold criticalNegative at bd
  linarith only [e,mul_lt_mul_of_pos_left bd (pow_pos rp 4),
    mul_le_mul_of_nonneg_right size (sq_nonneg (K*errorSize a))]

end Ricci5.Kummer.Forms.IndependentMarking
