import Ricci5.KummerCriticalCut

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! One signed flux controls the first negative energy at every spatial scale. -/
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


def criticalNegative (M : IndependentMarking) (a : ℝ) (β : SmoothPotentialTriple) :=
  ∫ y, criticalWeight a y * M.negativeTotal β y ∂flatMeasure

def criticalFlux (M : IndependentMarking) (R : ℝ) (β : SmoothPotentialTriple) :=
  ∫ y, M.tripleFlux (fun z => criticalCut R z * criticalCut R z) β y ∂flatMeasure

theorem negative_continuous (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β : SmoothPotentialTriple) : Continuous (M.negativeTotal β) := by
  have ct (i) : Continuous (M.negativeEnergy (β.val i)) := by
    have e : M.negativeEnergy (β.val i) =
        M.positiveEnergy (β.val i) - M.exactSquare (β.val i) := by
      funext y
      rw [Pi.sub_apply,← M.energy_split h (β.property i),sub_sub_cancel]
    rw [e]
    exact (M.positiveEnergy_continuous h (β.property i)).sub
      (M.testMoment_continuous (β.property i) (M.exact_regular (β.property i)))
  exact continuous_finsetSum Finset.univ fun i _ => ct i

theorem weighted_test_le {f g : Resolved → ℝ} (cf : Continuous f) (cg : Continuous g)
    {R : ℝ} (hr : 0 < R) (nn : ∀ y, 0 ≤ g y) (bd : ∀ y, f y ≤ criticalWeight (R^8) y) :
    (∫ y, f y * g y ∂flatMeasure) ≤ ∫ y, criticalWeight (R^8) y * g y ∂flatMeasure := by
  apply integral_mono ((cf.mul cg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((criticalWeight_cont (pow_pos hr _)).mul cg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  exact fun y => mul_le_mul_of_nonneg_right (bd y) (nn y)

theorem first_flux_window (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {R B L : ℝ} (hr : 0 < R)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (criticalCut R)) {β : SmoothPotentialTriple}
    (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2) :
    M.criticalFlux R β ≤ M.criticalNegative (R^8) β ∧
    M.criticalNegative (R^8) β ≤ M.criticalFlux R β + (B+L)*(errorSize (R^8))^2 := by
  let f := fun z => criticalCut R z * criticalCut R z
  have sf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f := sm.mul sm
  have cp : Continuous (M.positiveTotal β) :=
    continuous_finsetSum _ fun i _ => M.positiveEnergy_continuous h (β.property i)
  have cn := M.negative_continuous h β
  have pn (y) : 0 ≤ M.positiveTotal β y := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).1
  have nn (y) : 0 ≤ M.negativeTotal β y := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).2
  have ip := (weighted_test_le sf.continuous cp hr pn (criticalCut_le hr)).trans pos
  have np : 0 ≤ (∫ y, f y * M.positiveTotal β y ∂flatMeasure) :=
    integral_nonneg fun y => mul_nonneg (mul_self_nonneg _) (pn y)
  have le := weighted_test_le sf.continuous cn hr nn (criticalCut_le hr)
  have eq : (∫ y, f y * M.negativeTotal β y ∂flatMeasure) =
      (∫ y, f y * M.positiveTotal β y ∂flatMeasure) + M.criticalFlux R β :=
    M.local_balance h sf β
  unfold criticalNegative
  refine ⟨by linarith only [le,np,eq],?_⟩
  have rem (y) : criticalWeight (R^8) y * M.negativeTotal β y ≤
      f y * M.negativeTotal β y + R^(-(3/2):ℝ) * M.tripleEnergy (β.val-originTriple.val) y := by
    have b : M.negativeTotal β y ≤ M.tripleEnergy (β.val-originTriple.val) y := by
      rw [show originTriple.val = 0 from rfl,sub_zero]
      exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (M.energy_signs h _ _).1
    apply (mul_le_mul_of_nonneg_right (criticalCut_remainder hr y) (nn y)).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by positivity))
  have i₀ := ((criticalWeight_cont (pow_pos hr 8)).mul cn).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have i₁ := (sf.continuous.mul cn).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have i₂ := (M.energyGap_integrable h β originTriple).const_mul (R^(-(3/2):ℝ))
  have bound := integral_mono i₀ (i₁.add i₂) rem
  have sum := integral_add i₁ i₂
  simp only [Pi.add_apply,Pi.mul_apply,integral_const_mul] at sum bound
  rw [sum,eq] at bound
  have factor : R^(-(3/2):ℝ)*R^60 = (errorSize (R^8))^2 := by
    rw [errorSize,←Real.rpow_natCast_mul hr.le,←Real.rpow_mul_natCast hr.le,
      ←Real.rpow_add_natCast hr.ne']
    norm_num
  unfold energyGap at base
  linarith only [bound,ip,mul_le_mul_of_nonneg_left base (by positivity :
    (0:ℝ) ≤ R^(-(3/2):ℝ)),congrArg (L * ·) factor]

end Ricci5.Kummer.Forms.IndependentMarking
