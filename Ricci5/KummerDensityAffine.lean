import Ricci5.KummerMetricMeasure
import Ricci5.KummerPeriodVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! With the gluing radius fixed, the density defect on the resolution
is proportional to the fourth power of the Eguchi–Hanson scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem density_affine (P Q : BackgroundScale) (h : Q.S = P.S) (y : Resolved) :
    Q.relativeDensity y = 1 + (Q.a / P.a)^4 * (P.relativeDensity y - 1) := by
  have radial (x : ℝ) : Radial.density Q.a P.S x - 1 =
      (Q.a / P.a)^4 * (Radial.density P.a P.S x - 1) := by
    rw [Radial.density,Radial.density,add_sub_cancel_left,add_sub_cancel_left,
      ← mul_assoc,← mul_div_assoc,← mul_pow,div_mul_cancel₀ _ P.ha.ne']
  rw [BackgroundScale.relativeDensity,BackgroundScale.relativeDensity,
    h,add_sub_cancel_left,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · exact radial _
  · rw [mul_zero]

theorem period_density_affine {P : BackgroundScale} {u : ℝ}
    (sm : SmallScale P capScaleThreshold) (hu : u ∈ closedBall (0:ℝ) (Real.pi/2))
    (y : Resolved) :
    (periodBackground P u).relativeDensity y =
      1 + (areaCoordinate u)^4 * (P.relativeDensity y - 1) := by
  have hit := (areaCoordinate_period sm hu 0 false).1
  rw [periodBackground,density_affine P _ (capScaleChange_S P _) y,
    capScaleChange_a sm hit,mul_div_cancel_left₀ _ P.ha.ne']

end Ricci5.Kummer.RealGeometry
