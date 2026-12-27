import Ricci5.KummerTipSmoothIso
import Ricci5.KummerMassTransfer
import Ricci5.KummerAdditiveData
import Ricci5.KummerAdditiveIso

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single neighborhood of sixteen independent additive periods at
fixed Riemannian volume. For every order this controls the full Fréchet
derivative of both the rough Laplacian and the inverse, on the very
same fixed charts and with the same actual metric. -/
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

set_option maxHeartbeats 4000000 in
theorem cut_additive_smooth_isomorphism {m ν α : ℝ} (hm : 0 < m)
    (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (M N : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ n, 0 < M n ∧ 0 < N n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      AdditiveChartLaw hm P p δ ρ ∧
      ∃ (A : (Tip → ℝ) → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : (Tip → ℝ) → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (0:Tip → ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (0:Tip → ℝ) ρ) ∧
        ∀ u ∈ ball (0:Tip → ℝ) ρ,
          (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
            (additiveMetric hm P u)) = m ∧
          (∀ b side, markedArea (additiveMetric hm P u) b side =
            markedArea (additiveMetric hm P 0) b side + P.a^2 * u b) ∧
          (∀ side, HasFDerivAt (additivePeriods hm P side)
            (P.a^2 • ContinuousLinearMap.id ℝ (Tip → ℝ)) u) ∧
          (∀ f w, MetricEquation (additiveCharts m P p u) w f ↔ A u w = f) ∧
          (∀ f w, A u w = f ↔ w = T u f) ∧
          ∀ n, ‖iteratedFDeriv ℝ n A u‖ ≤ M n ∧ ‖iteratedFDeriv ℝ n T u‖ ≤ N n := by
  obtain ⟨r,δ,η,M,N,hr,hd,le,hη,_,_,get⟩ := tipwise_smooth_isomorphism lo hi ha hb
  obtain ⟨s,ρ,_,_,hs,hρ,_,_,inputs⟩ := additive_inputs hm (half_pos hη)
  obtain ⟨q,τ,D,G,H,hq,hτ,_,data⟩ := additive_data_smooth hm
  obtain ⟨t,ht,scale⟩ := small_background_scales
  obtain ⟨a,hA,small⟩ := Variational.eighth_radius_data
    (lt_min (lt_min hr hs) (lt_min hq capScaleThreshold_pos))
  refine ⟨min t a,δ,min ρ τ,massTransferCost D H M,massTransferCost D G N,lt_min ht hA,
    hd,le,lt_min hρ hτ,fun n => ⟨massTransferCost_pos _ _ _ n,massTransferCost_pos _ _ _ n⟩,?_⟩
  intro R hit
  obtain ⟨P,pa,S⟩ := scale R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {e : ℝ} (h : min (min r s) (min q capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le h,aux.2.1.trans_le h,aux.2.2.trans_le h⟩
  obtain ⟨p,valid,A,T,sa,st,act⟩ := get P (red ((min_le_left _ _).trans (min_le_left _ _)))
  have sm := red ((min_le_right _ _).trans (min_le_right _ _))
  have input := inputs P (red ((min_le_left _ _).trans (min_le_right _ _)))
  have jet := data P (red ((min_le_right _ _).trans (min_le_left _ _)))
  let U := ball (0:Tip → ℝ) (min ρ τ)
  have sub : U ⊆ ball (0:Tip → ℝ) ρ := ball_subset_ball (min_le_left _ _)
  let b := additiveScales m P
  let c := additiveFactor m P
  have mem (u) (hu : u ∈ U) : b u ∈ ball (1:Tip → ℝ) η :=
    closedBall_subset_ball (half_lt_self hη) (input u (sub hu)).2.1
  have both (u) (hu : u ∈ U) :
      MassJetBound (fun v => (c v)⁻¹ • A (b v)) u (massTransferCost D H M) ∧
      MassJetBound (fun v => c v • T (b v)) u (massTransferCost D G N) := by
    obtain ⟨d,g,j⟩ := jet u (ball_subset_ball (min_le_right _ _) hu)
    have en := mem u hu
    have est := (act _ en).2.2
    exact ⟨mass_transfer d j ⟨sa.contDiffAt (isOpen_ball.mem_nhds en),fun n => (est n).1⟩,
      mass_transfer d g ⟨st.contDiffAt (isOpen_ball.mem_nhds en),fun n => (est n).2⟩⟩
  refine ⟨P,pa,S,p,valid,additive_chart_law hm sm valid hd le
    (fun u hu => (input u (sub hu)).2.2.1),fun u => (c u)⁻¹ • A (b u),fun u => c u • T (b u),
    fun u hu => (both u hu).1.1.contDiffWithinAt,fun u hu => (both u hu).2.1.contDiffWithinAt,?_⟩
  intro u hu
  have h := (input u (sub hu)).1
  obtain ⟨eq,inv,_⟩ := act _ (mem u hu)
  obtain ⟨eq',inv'⟩ := metric_operators_scaled (additiveFactor_pos hm P u) _ _ eq inv
  exact ⟨balancedMetric_volume hm P _,additiveMetric_area hm sm (ball_subset_closedBall h),
    additivePeriods_derivative hm sm h,eq',inv',
    fun n => ⟨(both u hu).1.2 n,(both u hu).2.2 n⟩⟩

end Ricci5.Kummer.RealGeometry
