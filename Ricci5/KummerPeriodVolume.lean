import Ricci5.KummerAreaCoordinate
import Ricci5.KummerGlobalVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Volume factor for the cut family in the additive period coordinate.
The density here is integrated against the pushforward of unit-mass
flat measure. Thus the identity gives a normalized mass ratio. -/
noncomputable section
open Metric MeasureTheory
namespace Ricci5.Kummer.RealGeometry
open Concentration

def periodBackground (P : BackgroundScale) (u : ℝ) :=
  capScaleChange P (areaCoordinate u)

def periodRoot (P : BackgroundScale) (u : ℝ) :=
  Real.sqrt (CapVolume.mean (periodBackground P u))

theorem periodRoot_pos (P : BackgroundScale) (u : ℝ) : 0 < periodRoot P u :=
  Real.sqrt_pos.mpr (CapVolume.mean_pos _)

theorem periodRoot_formula {P : BackgroundScale} {u : ℝ}
    (sm : SmallScale P capScaleThreshold) (hu : u ∈ closedBall (0:ℝ) (Real.pi/2)) :
    periodRoot P u = Real.sqrt (1 - 8*Real.pi^2*P.a^4*(areaCoordinate u)^4) := by
  have hit := (areaCoordinate_period sm hu 0 false).1
  rw [periodRoot, CapVolume.mean, periodBackground, capScaleChange_a sm hit, mul_pow, ← mul_assoc]

theorem period_volume_one (P : BackgroundScale) (u : ℝ) :
    (∫ y, ((periodRoot P u)⁻¹)^2 * (periodBackground P u).relativeDensity y
      ∂CapVolume.flatMeasure) = 1 := by
  have pos := CapVolume.mean_pos (periodBackground P u)
  rw [integral_const_mul, CapVolume.integral_density, inv_pow, periodRoot,
    Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']

end Ricci5.Kummer.RealGeometry

