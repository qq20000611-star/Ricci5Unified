import Ricci5.KummerScaleVariation
import Ricci5.KummerBoxRegular
import Ricci5.KummerBoxNearby

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Operator estimates from the metric matrices. The family may use
different parameter labels in every chart and on every background.
Only the intrinsic overlap law is left as a condition on the drift. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance invBoxJet1 : NormedAddCommGroup FullJet := inferInstance
local instance invBoxJet2 : NormedSpace ℝ FullJet := inferInstance
local instance invBoxJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance invBoxJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → SecondOrder.MetricField}

theorem cut_box_inverse (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ {S : Set X} {o : X → E} {t ρ : ℝ} {g : (ℝ × X) → SecondOrder.MetricField},
      SmoothMetricBox S o t ρ δ g →
      ∃ η M : ℝ, 0 < η ∧ 0 < M ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ a : Resolved → X, (∀ y, a y ∈ S) → (∀ y, o (a y) = (L.patch y).center) →
      (∀ y, Set.EqOn (g (t,a y)) ((L.patch y).metric P) (ball (L.patch y).center δ)) →
      ∀ b ∈ closedBall t η, DriftCompatible P L.patch ν α δ (boxMetrics g a b) →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*dist b t ∧
        ∀ f u, MetricEquation (boxMetrics g a b) u f ↔ u = T f := by
  obtain ⟨r,d,B,hr,hd,le,hB,get⟩ := cut_scale_nearby_solver lo hi ha hb
  refine ⟨r,d,B,hr,hd,le,hB,?_⟩
  intro S o t ρ g h
  obtain ⟨K,hK,near⟩ := h.nearby hd le ha hb
  obtain ⟨s,M,hs,hm,solve⟩ := get K hK.le
  refine ⟨min ρ s,M,lt_min h.radius hs,hm,?_⟩
  intro P small
  obtain ⟨L,inv⟩ := solve P small
  refine ⟨L,?_⟩
  intro a mem center base b hit law
  obtain ⟨left,right⟩ := le_min_iff.mp (mem_closedBall.mp hit)
  exact inv dist_nonneg right
    (near a mem center base b (mem_closedBall.mpr left) _ le_rfl) law

set_option maxHeartbeats 1200000 in
theorem cut_box_variation (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ {S : Set X} {o : X → E} {t ρ : ℝ} {g : (ℝ × X) → SecondOrder.MetricField},
      SmoothMetricBox S o t ρ δ g →
      ∃ N : ℝ, 0 < N ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ a : Resolved → X, (∀ y, a y ∈ S) → (∀ y, o (a y) = (L.patch y).center) →
      (∀ y, Set.EqOn (g (t,a y)) ((L.patch y).metric P) (ball (L.patch y).center δ)) →
      (∀ᶠ b in 𝓝 t, DriftCompatible P L.patch ν α δ (boxMetrics g a b)) →
      ∃ T D, MetricVariation P L.patch ν α δ B (boxMetrics g a) (boxJet g a t) t T D ∧
        ‖D‖ ≤ N ∧ ‖deriv T t‖ ≤ 4*B^2*N := by
  obtain ⟨r,d,B,hr,hd,le,hB,get⟩ := cut_scale_variation lo hi ha hb
  refine ⟨r,d,B,hr,hd,le,hB,?_⟩
  intro S o t ρ g h
  obtain ⟨K,hK,near⟩ := h.nearby hd le ha hb
  obtain ⟨M,hm,bound⟩ := h.jet_bound hd le ha hb
  obtain ⟨η,C,hη,hc,path⟩ := get K hK.le
  refine ⟨4*C*M,by positivity,?_⟩
  intro P small
  obtain ⟨L,applyPath⟩ := path P small
  refine ⟨L,?_⟩
  intro a mem center base law
  have close : ∀ᶠ b in 𝓝 t, NearbyMetric P L.patch α d η K (boxMetrics g a b) ∧
      DriftCompatible P L.patch ν α d (boxMetrics g a b) := by
    filter_upwards [closedBall_mem_nhds t h.radius,closedBall_mem_nhds t hη,law] with b left right ok
    exact ⟨near a mem center base b left η (mem_closedBall.mp right),ok⟩
  obtain ⟨T,D,var,est⟩ := applyPath close (h.lipschitz a mem center)
  obtain ⟨size,osc⟩ := bound a mem center
  obtain ⟨op,inverse⟩ := est M hm.le size osc
  exact ⟨T,D,var,op,inverse.trans_eq (by ring)⟩

end Ricci5.Kummer.RealGeometry
