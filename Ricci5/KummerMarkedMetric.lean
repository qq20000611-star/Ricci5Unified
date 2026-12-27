import Ricci5.KummerTipChoice
import Ricci5.KummerExteriorPair
import Ricci5.KummerLocalMetricChoice
import Ricci5.KummerPeriodVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! One smooth metric with independently assigned exceptional areas.
The local background itself may jump in a flat window. Its value
on the tangent bundle is locally that of one fixed smooth metric. -/
noncomputable section
open Bundle Manifold Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric DifferentialGeometry DifferentialGeometry.Geometry

def markedScale (P : BackgroundScale) (u : Tip → ℝ) (y : Resolved) :=
  periodBackground P (u (tipAt y))

theorem markedScale_cut (P : BackgroundScale) (u : Tip → ℝ) (y : Resolved) :
    (markedScale P u y).S = P.S := capScaleChange_S _ _

theorem markedScale_local (P : BackgroundScale) (u : Tip → ℝ) (y : Resolved) :
    ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace realModel z,
      pairing (markedScale P u z) z v w = pairing (markedScale P u y) z v w := by
  rcases tipAt_locally P y with near | ext
  · filter_upwards [near] with z h
    intro v w
    rw [markedScale,markedScale,h]
  · filter_upwards [(exterior_open P.S).mem_nhds ext] with z h
    intro v w
    exact (exterior_pairing_eq P _ (markedScale_cut P u z) h v w).trans
      (exterior_pairing_eq P _ (markedScale_cut P u y) h v w).symm

def markedMetric (P : BackgroundScale) (u : Tip → ℝ) :
    SmoothRiemannianMetric realModel Resolved :=
  smoothChosenMetric (markedScale P u) (markedScale_local P u)

theorem markedMetric_pair (P : BackgroundScale) (u : Tip → ℝ)
    (y : Resolved) (v w : TangentSpace realModel y) :
    (markedMetric P u).inner y v w = pairing (markedScale P u y) y v w :=
  smoothChosenMetric_pair _ _ y v w

theorem markedMetric_exterior (P : BackgroundScale) (u : Tip → ℝ)
    {y : Resolved} (h : y ∈ exterior P.S) (v w : TangentSpace realModel y) :
    (markedMetric P u).inner y v w = (smoothMetric P).inner y v w := by
  rw [markedMetric_pair,smoothMetric_pair]
  exact exterior_pairing_eq P _ (markedScale_cut P u y) h v w

theorem markedMetric_cap (P : BackgroundScale) (u : Tip → ℝ)
    (b : Tip) (side : Bool) (p : affineDomain)
    (v w : TangentSpace realModel (chartParam b side p)) :
    (markedMetric P u).inner (chartParam b side p) v w =
      (smoothMetric (periodBackground P (u b))).inner (chartParam b side p) v w := by
  rw [markedMetric_pair,smoothMetric_pair,markedScale,tipAt_cap]

theorem markedMetric_zero (P : BackgroundScale)
    (y : Resolved) (v w : TangentSpace realModel y) :
    (markedMetric P 0).inner y v w = (smoothMetric P).inner y v w := by
  rw [markedMetric_pair,smoothMetric_pair,markedScale,periodBackground,Pi.zero_apply,
    areaCoordinate_zero,capScaleChange_one]

end Ricci5.Kummer.RealGeometry
