import Ricci5.KummerMarkedPeriods
import Ricci5.KummerMarkedNormalization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A positive homothety multiplies the real two-dimensional
exceptional area by the first power of the metric factor. -/
noncomputable section
open Metric MeasureTheory
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem marked_normalized_area {m : ℝ} (hm : 0 < m) (P : BackgroundScale)
    (u : Tip → ℝ) (b : Tip) (side : Bool) :
    markedArea (markedNormalized hm P u) b side =
      Real.sqrt (m / markedVolume P u) * markedArea (markedMetric P u) b side := by
  let c := Real.sqrt (m / markedVolume P u)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  rw [markedArea,markedArea,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [markedAreaDensity,markedNormalized_pair]
  have id (a d r : ℝ) : Real.sqrt (c*a * (c*d) - (c*r)^2) =
      c * Real.sqrt (a*d-r^2) := by
    rw [show c*a * (c*d) - (c*r)^2 = c^2 * (a*d-r^2) by ring,
      Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  exact id _ _ _

theorem marked_normalized_formula {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2)) (b : Tip) (side : Bool) :
    markedArea (markedNormalized hm P u) b side =
      Real.sqrt (m / markedVolume P u) * (P.a^2 * (Real.pi + u b)) := by
  rw [marked_normalized_area,marked_area_formula sm hu]

end Ricci5.Kummer.RealGeometry
