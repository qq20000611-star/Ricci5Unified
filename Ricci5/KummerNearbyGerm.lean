import Ricci5.KummerRowNearby

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The perturbation hypotheses depend only on the metric in the open
patch. Each point of the closed half ball has a full neighborhood there,
so replacing a metric preserves all derivative and Hölder constants. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem NearbyMetric.congr {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {α δ ε K : ℝ} {m n : ChartMetrics} (h : NearbyMetric P p α δ ε K m)
    (hd : 0 < δ) (e : ∀ y, EqOn (m y) (n y) (ball (p y).center δ)) :
    NearbyMetric P p α δ ε K n := by
  have half := half_lt_self hd
  refine ⟨?_,?_,h.reference,?_,h.baseRow,?_⟩
  · intro y x hx
    have reg := h.regular y x hx
    have inside := isOpen_ball.mem_nhds hx
    constructor
    · filter_upwards [inside,reg.positive] with z hz pos
      rwa [← e y hz]
    · intro i j
      apply (reg.smooth i j).congr_of_eventuallyEq
      filter_upwards [inside] with z hz
      simp only [e y hz]
  · intro y x hx i j
    rw [← e y (closedBall_subset_ball half hx)]
    exact h.inverse y x hx i j
  · intro y i
    apply (h.row y i).congr_of_ball half
    intro x hx
    simp only [e y hx]
  · intro y i
    apply (h.change y i).congr_of_ball half
    intro x hx
    simp only [e y hx]

end Ricci5.Kummer.RealGeometry
