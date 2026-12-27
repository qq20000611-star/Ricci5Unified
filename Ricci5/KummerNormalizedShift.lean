import Ricci5.KummerAreaHorizontal
import Ricci5.KummerHomotheticEquation
import Ricci5.KummerNormalizedGauge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Normalization multiplies the metric and the solved one-form by the
same spatial constant. Raising the form cancels the two factors; the
horizontal tensor retains the derivative of the varying normalization. -/
noncomputable section
open Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ u : ℝ}

def normalizedShift (c : ℝ → ℝ) (u : ℝ) (v : WeightedC2 P p ν α δ) (y : Resolved) : E → E :=
  raisedOne (scaledCharts (areaPath P p (areaCoordinate u)) (c u) y) (chartGauge v y)

def periodHorizontal (u : ℝ) (w : WeightedC2 P p ν α δ) (y : Resolved) : MetricField :=
  periodRate P (p y) u - raisedLie (areaPath P p (areaCoordinate u) y) (chartGauge w y)

def normalizedHorizontal (c : ℝ → ℝ) (u : ℝ) (v : WeightedC2 P p ν α δ)
    (y : Resolved) : MetricField :=
  normPeriodRate P (p y) c u -
    raisedLie (scaledCharts (areaPath P p (areaCoordinate u)) (c u) y) (chartGauge v y)

theorem chartGauge_smul (a : ℝ) (w : WeightedC2 P p ν α δ) (y : Resolved) :
    chartGauge (a • w) y = a • chartGauge w y := by
  funext x
  simp only [chartGauge, map_smul, SchauderPatch.read_smul, Pi.smul_apply]
  rw [smul_comm]

theorem normalized_shift_eq (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2))
    {c : ℝ → ℝ} (hc : 0 < c u) (w : WeightedC2 P p ν α δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    normalizedShift c u (c u • w) y x = areaShift (areaCoordinate u) w y x := by
  have reg := areaPath_regular_at sm valid le hit y x hx
  let g := areaPath P p (areaCoordinate u) y x
  have inv : (c u • g)⁻¹ = (c u)⁻¹ • g⁻¹ := by
    let := invertibleOfNonzero hc.ne'
    simpa only [invOf_eq_inv] using!
      Matrix.inv_smul g (c u) (isUnit_iff_ne_zero.mpr reg.at_point.det_pos.ne')
  unfold normalizedShift areaShift raisedOne scaledCharts
  rw [chartGauge_smul, Pi.smul_apply, inv, Matrix.smul_mulVec, Matrix.mulVec_smul,
    inv_smul_smul₀ hc.ne']

theorem normalized_horizontal_eq (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    {c : ℝ → ℝ} (hc : 0 < c u) (dc : DifferentiableAt ℝ c u)
    (w : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    normalizedHorizontal c u (c u • w) y x =
      deriv c u • areaPath P p (areaCoordinate u) y x + c u • periodHorizontal u w y x := by
  have reg := areaPath_regular_at sm valid le hit y x hx
  have lie := raisedLie_homothety (u:=chartGauge w y) hc (regular_smul reg hc)
    (contDiffAt_pi.mp (chartGauge_regular w y hx))
  unfold normalizedHorizontal scaledCharts periodHorizontal
  rw [Pi.sub_apply, Pi.sub_apply, chartGauge_smul, lie,
    normPeriodRate_eq sm (valid y) le hit diff dc hx, smul_sub, add_sub_assoc]
  rfl


theorem areaShift_smul (b a : ℝ) (w : WeightedC2 P p ν α δ) (y : Resolved) (x : E) :
    areaShift b (a • w) y x = a • areaShift b w y x := by
  rw [areaShift, areaShift, raisedOne, raisedOne, chartGauge_smul, Pi.smul_apply,
    Matrix.mulVec_smul]

theorem period_horizontal_eq (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    (w : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    periodHorizontal u (deriv areaCoordinate u • w) y x =
      deriv areaCoordinate u • areaHorizontal (areaCoordinate u) w y x := by
  let a := deriv areaCoordinate u
  let g := areaPath P p (areaCoordinate u) y
  have reg : LocalMetric.RegularAt g x := areaPath_regular_at sm valid le hit y x hx
  have de : gradOne g (chartGauge (a • w) y) x = a • gradOne g (chartGauge w y) x := by
    rw [chartGauge_smul]
    ext i j
    simp only [gradOne, connOne, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      LocalMetric.partial_scale, mul_sub, Finset.mul_sum]
    simp only [mul_left_comm a]
  have lie (v : WeightedC2 P p ν α δ) := raisedLie_eq (u:=chartGauge v y) reg
    (contDiffAt_pi.mp (chartGauge_regular v y hx))
  unfold periodHorizontal areaHorizontal
  rw [Pi.sub_apply, Pi.sub_apply, periodRate_eq sm (valid y) le hit diff hx, lie, lie,
    de, Matrix.transpose_smul, smul_sub, smul_add]

end Ricci5.Kummer.RealGeometry
