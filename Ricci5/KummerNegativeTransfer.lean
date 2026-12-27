import Ricci5.KummerScaleConcentration

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Pointwise comparison with the linear solution in the moving negative plane. -/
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


theorem negativePart_sub (M : IndependentMarking) {a b : RealCovector}
    (ha : SmoothCovector a) (hb : SmoothCovector b) (y : Resolved) :
    M.negativePart (a-b) y = M.negativePart a y - M.negativePart b y := by
  have d := exactTest_sub_frame ha hb (M.atlas.frame y)
  unfold exactTest at d
  simp only [negativePart,positivePart,planeCoeff,d,M.pairedDerivative_sub ha hb,Pi.sub_apply,
    Matrix.mulVec_sub,map_sub]
  abel

theorem negative_triangle (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {a b : RealCovector} (ha : SmoothCovector a)
    (hb : SmoothCovector b) (y : Resolved) :
    M.negativeEnergy b y ≤ 2*M.negativeEnergy a y + 2*M.negativeEnergy (b-a) y := by
  have z := (M.energy_signs h ((b-a)-a) y).2
  have eq (U V : Two) : -formPf (U - V - V) =
      2 * -formPf V + 2 * -formPf (U-V) - -formPf U := by
    simp only [formPf,pf,ContinuousAlternatingMap.sub_apply]
    ring
  unfold negativeEnergy at z ⊢
  rw [M.negativePart_sub (smoothCovector_sub hb ha) ha,M.negativePart_sub hb ha,eq,
    sub_div,add_div,mul_div_assoc,mul_div_assoc] at z
  rw [M.negativePart_sub hb ha]
  exact sub_nonneg.mp z

theorem negativeTotal_le_gap (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β α : SmoothPotentialTriple) (y : Resolved) :
    M.negativeTotal β y ≤ 2*M.negativeTotal α y + 2*M.tripleEnergy (β.val-α.val) y := by
  rw [negativeTotal,negativeTotal,tripleEnergy,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply,exactEnergy]
  linarith only [M.negative_triangle h (α.property i) (β.property i) y,
    (M.energy_signs h (β.val i - α.val i) y).1]

theorem ScaleGap.transfer {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K B ν : ℝ} {β α : SmoothPotentialTriple}
    (w : M.ScaleGap a B β α) (h : M.Realizes p s) (ha : 0 < a)
    (enough : B < ν*(K^2/16))
    (first : M.NegativeBudget a (K/2) α)
    (osc : M.GapOscillation a ν (K^2/16) β α) :
    M.NegativeBudget a K β := by
  intro y
  have e := w.pointwise h ha (by positivity) enough osc y
  unfold gapDensity at e
  linarith only [e,first y,mul_le_mul_of_nonneg_left (M.negativeTotal_le_gap h β α y)
    (sq_nonneg (physicalWeight a y))]

end Ricci5.Kummer.Forms.IndependentMarking
