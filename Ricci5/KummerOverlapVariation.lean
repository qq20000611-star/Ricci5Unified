import Ricci5.KummerOverlapSolver
import Ricci5.KummerUniformVariation
import Ricci5.KummerVariationEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same two overlap conditions give a single perturbation radius
and first-variation constants for an entire family of backgrounds.
Differentiation itself takes place in the spaces of each fixed atlas. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance overlapJet1 : NormedAddCommGroup FullJet := inferInstance
local instance overlapJet2 : NormedSpace ℝ FullJet := inferInstance
local instance overlapJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance overlapJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1200000 in
theorem overlap_regular_variation {ν α δ B K θ H : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hB : 0 ≤ B) (hk : 0 ≤ K)
    (ht : 0 < θ) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {P : BackgroundScale} (L : PhysicalSolver P ν α δ B),
      P.a ≤ 1 → OverlapTransitions P L.patch ν (δ/2) θ H →
      ∀ {m : ℝ → ChartMetrics} {d : ℝ → JetRows} {t : ℝ},
      (∀ᶠ a in 𝓝 t, NearbyMetric P L.patch α δ η K (m a) ∧
        DriftCompatible P L.patch ν α δ (m a)) →
      LipschitzJetDerivative L.patch δ m d t →
      ∃ T D, MetricVariation P L.patch ν α δ B m (d t) t T D ∧
        ∀ M : ℝ, 0 ≤ M →
        (∀ y j, ∀ x ∈ closedBall (L.patch y).center (δ/2), ‖d t y j x‖ ≤ M) →
        (∀ y j, ∀ x ∈ closedBall (L.patch y).center (δ/2),
          ∀ z ∈ closedBall (L.patch y).center (δ/2), ‖d t y j x - d t y j z‖ ≤ M * dist x z ^ α) →
        ‖D‖ ≤ 4*C*M ∧ ‖deriv T t‖ ≤ 16*B^2*C*M := by
  have hs := half_pos hd
  have lt := half_lt_self hd
  obtain ⟨r,G,r0,r1,g0,short⟩ := short_of_overlap (H:=H) lo hd hs lt.le ht
  obtain ⟨η,C,hη,hC,path⟩ := uniform_regular_variation lo ha hb hd le hB hk r0 r1 g0.le
  refine ⟨η,C,hη,hC,?_⟩
  intro P L small change m d t near jet
  obtain ⟨T,D,var,cmp⟩ := path L small (short small L.valid_patch change) near jet
  refine ⟨T,D,var,?_⟩
  intro M hm size osc
  exact ⟨var.action.bound cmp hC.le hs lt (lt.le.trans le) ha hb hm size osc,
    var.inverse_estimate cmp hC.le hs lt (lt.le.trans le) ha hb hm size osc⟩

end Ricci5.Kummer.RealGeometry
