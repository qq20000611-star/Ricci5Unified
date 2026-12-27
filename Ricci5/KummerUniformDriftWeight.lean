import Ricci5.KummerCenterWeight
import Ricci5.KummerMetricDrift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The drift assembled from center values has a uniform physical
weighted bound. This estimate uses no information about overlaps. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem uniform_drift_weight {δ ν K : ℝ} (hd : 0 < δ) (lo : 0 < ν) (hk : 0 ≤ K) :
    ∃ D > 0, ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {α s ε : ℝ} {m : ChartMetrics}, P.a ≤ 1 →
      ∀ (valid : ∀ y, (p y).valid P y δ) (hs : 0 < s), s < δ → s ≤ 1 →
        0 < α → α < 1 → 0 ≤ ε → ∀ (h : MetricControl P p α s ε K m)
          (u : WeightedC2 P p ν α δ),
        atWeight (geometry P) (ν+2) (h.linear valid hd hs ν u) (D*ε*‖u‖) := by
  obtain ⟨C, hc, bound⟩ := uniform_center_weight hd lo hk
  have hp : 0 < driftCost K + 1 := add_pos_of_nonneg_of_pos (driftCost_nonneg hk) one_pos
  refine ⟨C * (driftCost K + 1), mul_pos hc hp, ?_⟩
  intro P p α s ε m small valid hs lt le ha hb he h u
  rw [mul_assoc C _ ε, mul_assoc C]
  apply bound small valid (fun y => (h y).inverseRight _ (mem_closedBall_self hs.le))
    (mul_nonneg (mul_nonneg hp.le he) (norm_nonneg u))
  intro y j
  have k := h y
  have a := k.connection.rough_difference (u.bound.localBound y s lt) hs le ha hb
    k.regLeft k.regRight j
  change |(p y).read P (ν+2) (assemble valid hd (ν+2)
    (driftRows P p ν m (WeightedC2.toForm u))) (p y).center j| ≤ _
  rw [assemble_center]
  exact (a.sup _ (mem_closedBall_self hs.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) he) (norm_nonneg u))

end Ricci5.Kummer.RealGeometry
