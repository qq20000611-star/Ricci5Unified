import Ricci5.KummerTipChoice
import Ricci5.KummerRelativeBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each fixed Schauder patch uses the scale of its selected tip.
All six local metric bounds retain the constants of the scalar family.
Compatibility on overlaps is a separate assertion. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

def tipwisePath (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (b : Tip → ℝ) : ChartMetrics :=
  fun y => areaPath P p (b (tipAt y)) y

theorem tipwise_near {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {b : Tip → ℝ} {α δ ε K : ℝ}
    (hits : ∀ t, b t ∈ closedBall (1:ℝ) (1/2))
    (bound : ∀ t, dist (b t) 1 ≤ ε)
    (near : ∀ c ∈ closedBall (1:ℝ) (1/2), ∀ d : ℝ, dist c 1 ≤ d →
      NearbyMetric P p α δ d K (areaPath P p c)) :
    NearbyMetric P p α δ ε K (tipwisePath P p b) := by
  have local_bound (y : Resolved) := near _ (hits (tipAt y)) ε (bound (tipAt y))
  exact ⟨fun y => (local_bound y).regular y,
    fun y => (local_bound y).inverse y,
    fun y => (local_bound y).reference y,
    fun y => (local_bound y).row y,
    fun y => (local_bound y).baseRow y,
    fun y => (local_bound y).change y⟩

end Ricci5.Kummer.RealGeometry
