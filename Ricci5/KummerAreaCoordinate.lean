import Ricci5.KummerCapAreaPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The additive area parameter on the common radial line of the
sixteen exceptional periods, together with the derivative conversion
for normed-space valued families. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

def areaCoordinate (u : ℝ) := Real.sqrt (1 + u / Real.pi)

theorem areaCoordinate_zero : areaCoordinate 0 = 1 := by
  simp [areaCoordinate]

theorem areaCoordinate_deriv : HasDerivAt areaCoordinate (1/(2*Real.pi)) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).div_const Real.pi).const_add 1).sqrt (by norm_num)
  unfold areaCoordinate
  simpa only [zero_div, add_zero, Real.sqrt_one, mul_one, div_div,
    mul_comm Real.pi] using h

theorem areaCoordinate_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E} {W : E} (h : HasDerivAt T W 1) :
    HasDerivAt (fun u => T (areaCoordinate u)) ((1/(2*Real.pi)) • W) 0 := by
  rw [← areaCoordinate_zero] at h
  exact h.scomp 0 areaCoordinate_deriv

theorem areaCoordinate_period {P : BackgroundScale} (hP : SmallScale P capScaleThreshold)
    {u : ℝ} (hu : u ∈ closedBall (0:ℝ) (Real.pi/2)) (tip : Tip) (side : Bool) :
    areaCoordinate u ∈ closedBall (1:ℝ) (1/2) ∧
      capAreaPeriod P tip side (areaCoordinate u) =
        capAreaPeriod P tip side 1 + P.a^2*u :=
  cap_relative_period hP hu tip side

end Ricci5.Kummer.RealGeometry
