import Ricci5.KummerChosenArea
import Ricci5.KummerMarkedVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Sixteen independently varying real exceptional periods,
evaluated by the Gram area of the actual marked Riemannian metric. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem marked_area_change {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2)) (b : Tip) (side : Bool) :
    markedArea (markedMetric P u) b side =
      markedArea (smoothMetric P) b side + P.a^2 * u b := by
  rw [markedMetric,markedArea_eq P (u b) _ _ b side (by
    intro z
    rw [markedScale,tipAt_line]),markedArea_base]
  exact (areaCoordinate_period sm (marked_param_mem hu b) b side).2

theorem marked_area_formula {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2)) (b : Tip) (side : Bool) :
    markedArea (markedMetric P u) b side = P.a^2 * (Real.pi + u b) := by
  rw [marked_area_change sm hu,markedArea_base,cap_area_period sm (mem_ball_self one_pos)]
  ring

def markedPeriods (P : BackgroundScale) (side : Bool) (u : Tip → ℝ) :=
  fun b => markedArea (markedMetric P u) b side

theorem marked_periods_derivative {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ ball (0 : Tip → ℝ) (Real.pi/2)) (side : Bool) :
    HasFDerivAt (markedPeriods P side)
      (P.a^2 • ContinuousLinearMap.id ℝ (Tip → ℝ)) u := by
  let base : Tip → ℝ := fun b => markedArea (smoothMetric P) b side
  have h := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (P.a^2)).const_add base
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact funext fun b => marked_area_change sm (ball_subset_closedBall hv) b side

theorem marked_periods_injective {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    (side : Bool) :
    Set.InjOn (markedPeriods P side) (closedBall (0 : Tip → ℝ) (Real.pi/2)) := by
  intro u hu v hv eq
  funext b
  have val := congrFun eq b
  unfold markedPeriods at val
  rw [marked_area_change sm hu,marked_area_change sm hv] at val
  exact mul_left_cancel₀ (pow_ne_zero 2 P.ha.ne') (add_left_cancel val)

end Ricci5.Kummer.RealGeometry
