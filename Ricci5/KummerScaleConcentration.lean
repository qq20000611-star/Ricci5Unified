import Ricci5.KummerScaleEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A local concentration estimate. The spatial weight is frozen at the centre. -/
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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {a B : ℝ}
  {β α : SmoothPotentialTriple}

def gapDensity (M : IndependentMarking) (a : ℝ) (β α : SmoothPotentialTriple)
    (y z : Resolved) : ℝ :=
  (physicalWeight a y)^2 * M.tripleEnergy (β.val-α.val) z

theorem ScaleGap.concentration (w : M.ScaleGap a B β α) (h : M.Realizes p s)
    (ha : 0 < a) (y : Resolved) {U : Set Resolved} (hu : MeasurableSet U)
    {t : ℝ} (bad : ∀ z ∈ U, t * (errorSize a)^2 ≤ M.gapDensity a β α y z) :
    flatMeasure.real U * t ≤ B * (radiusAt a y)^4 := by
  have ig : Integrable (M.gapDensity a β α y) flatMeasure :=
    (M.energyGap_integrable h β α).const_mul _
  have nn (z) : 0 ≤ M.gapDensity a β α y z :=
    mul_nonneg (sq_nonneg _) (M.tripleEnergy_nonneg h _ _)
  have e := (setIntegral_mono_on (integrable_const _).integrableOn ig.integrableOn hu bad).trans
    (setIntegral_le_integral ig (ae_of_all _ nn))
  rw [setIntegral_const,smul_eq_mul,←mul_assoc] at e
  have ip : 0 < errorSize a := Real.rpow_pos_of_pos ha _
  apply le_of_mul_le_mul_right _ (pow_pos ip 2)
  apply e.trans
  unfold gapDensity
  rw [integral_const_mul]
  exact w y

theorem ScaleGap.sample (w : M.ScaleGap a B β α) (h : M.Realizes p s)
    (ha : 0 < a) (y : Resolved) {U : Set Resolved} (hu : MeasurableSet U)
    {ν t : ℝ} (ht : 0 ≤ t) (enough : B < ν*t)
    (size : ν * (radiusAt a y)^4 ≤ flatMeasure.real U) :
    ∃ z ∈ U, M.gapDensity a β α y z < t * (errorSize a)^2 := by
  by_contra! all
  have e := (mul_le_mul_of_nonneg_right size ht).trans (w.concentration h ha y hu all)
  have rp := ha.trans_le (radius_lower ha y)
  linarith only [e,mul_lt_mul_of_pos_right enough (pow_pos rp 4)]

/-- A one-sided oscillation hypothesis on a set of physical volume.
The set may depend on the inputs, the centre and the scale. -/
def GapOscillation (M : IndependentMarking) (a ν δ : ℝ) (β α : SmoothPotentialTriple) : Prop :=
  ∀ y, ∃ U : Set Resolved, MeasurableSet U ∧ ν * (radiusAt a y)^4 ≤ flatMeasure.real U ∧
    ∀ z ∈ U, M.gapDensity a β α y y ≤ M.gapDensity a β α y z + δ*(errorSize a)^2

theorem ScaleGap.pointwise (w : M.ScaleGap a B β α) (h : M.Realizes p s)
    (ha : 0 < a) {ν t δ : ℝ} (ht : 0 ≤ t) (enough : B < ν*t)
    (osc : M.GapOscillation a ν δ β α) (y : Resolved) :
    M.gapDensity a β α y y ≤ (t+δ) * (errorSize a)^2 := by
  obtain ⟨U,hu,size,localBound⟩ := osc y
  obtain ⟨z,hz,lt⟩ := w.sample h ha y hu ht enough size
  rw [add_mul]
  exact (localBound z hz).trans (add_le_add_left lt.le _)

end Ricci5.Kummer.Forms.IndependentMarking
