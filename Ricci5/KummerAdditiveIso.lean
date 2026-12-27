import Ricci5.KummerAdditiveCharts
import Ricci5.KummerAllQuadraticScales

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform linear estimates for the cut metric with prescribed total
volume and sixteen independent additive exceptional areas. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open MeasureTheory DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

set_option maxHeartbeats 3600000 in
theorem cut_additive_isomorphism {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ ρ M N : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ 0 < M ∧ 0 < N ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      AdditiveChartLaw hm P p δ ρ ∧
      ∀ u ∈ ball (0 : Tip → ℝ) ρ,
        (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
          (additiveMetric hm P u)) = m ∧
        (∀ b side, markedArea (additiveMetric hm P u) b side =
          markedArea (additiveMetric hm P 0) b side + P.a^2 * u b) ∧
        (∀ side, HasFDerivAt (additivePeriods hm P side)
          (P.a^2 • ContinuousLinearMap.id ℝ (Tip → ℝ)) u) ∧
        ∃ (A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
          (T : TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ),
          ‖A‖ ≤ M ∧ ‖T‖ ≤ N ∧
          (∀ f w, MetricEquation (additiveCharts m P p u) w f ↔ A w = f) ∧
          (∀ f w, A w = f ↔ w = T f) := by
  obtain ⟨r,δ,B,η,_,C,hr,hd,le,hB,hη,_,hC,get⟩ := tipwise_isomorphism lo hi ha hb
  obtain ⟨s,ρ,c,D,hs,hρ,hc,hD,inputs⟩ := additive_inputs hm hη
  obtain ⟨t,ht,scale⟩ := small_background_scales
  obtain ⟨a,hA,small⟩ := Variational.eighth_radius_data (lt_min hr (lt_min hs capScaleThreshold_pos))
  refine ⟨min t a,δ,ρ,c⁻¹*C,D*(2*B),lt_min ht hA,hd,le,hρ,by positivity,by positivity,?_⟩
  intro R hit
  obtain ⟨P,pa,S⟩ := scale R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {e : ℝ} (h : min r (min s capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le h,aux.2.1.trans_le h,aux.2.2.trans_le h⟩
  obtain ⟨L,solve⟩ := get P (red (min_le_left _ _))
  have sm := red ((min_le_right _ _).trans (min_le_right _ _))
  have input := inputs P (red ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨P,pa,S,L.patch,L.valid_patch,additive_chart_law hm sm L.valid_patch hd le
    (fun u hu => (input u hu).2.2.1),?_⟩
  intro u hu
  obtain ⟨h,scalehit,_,low,up⟩ := input u hu
  obtain ⟨U,norm,inv,_,eq⟩ := solve _ scalehit
  exact ⟨balancedMetric_volume hm P _,additiveMetric_area hm sm (ball_subset_closedBall h),
    additivePeriods_derivative hm sm h,scaled_operator_pair U hc low up norm inv eq⟩

end Ricci5.Kummer.RealGeometry
