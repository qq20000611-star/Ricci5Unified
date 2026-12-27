import Ricci5.KummerNormalizedShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In each spatial chart a positive factor depending only on the period
does not change the connection. Thus the Lie term for an arbitrary
prescribed one-form uses the covariant derivative of the original metric. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

theorem normPeriodRate_entry (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (c : ℝ → ℝ) (u : ℝ) (y : Resolved) (x : E) (i j : Fin 4) :
    normPeriodRate P (p y) c u x i j =
      deriv (fun t => c t * areaPath P p (areaCoordinate t) y x i j) u := rfl

theorem normalized_horizontal_components {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ u : ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) {c : ℝ → ℝ} (hc : 0 < c u)
    (w : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ)
    (i j : Fin 4) :
    normalizedHorizontal c u w y x i j = normPeriodRate P (p y) c u x i j -
      (gradOne (areaPath P p (areaCoordinate u) y) (chartGauge w y) x i j +
       gradOne (areaPath P p (areaCoordinate u) y) (chartGauge w y) x j i) := by
  have reg := areaPath_regular_at sm valid le hit y x hx
  have lie := raisedLie_eq (u:=chartGauge w y) (regular_smul reg hc)
    (contDiffAt_pi.mp (chartGauge_regular w y hx))
  unfold normalizedHorizontal scaledCharts
  rw [Pi.sub_apply, lie, FibreScale.grad hc]
  rfl

end Ricci5.Kummer.RealGeometry
