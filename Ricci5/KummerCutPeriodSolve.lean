import Ricci5.KummerCutSmoothSolve
import Ricci5.KummerPeriodTransfer
import Ricci5.KummerPeriodUnique
import Ricci5.KummerAllQuadraticScales

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An actual fixed-complex-structure additive period line at every
small eighth-power scale, with genuine parameter derivatives of the
operator, inverse and Bianchi correction in their weighted norms. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option maxHeartbeats 3600000 in
theorem cut_period_smooth_solve {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (M N C : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ ρ ≤ Real.pi/2 ∧
      (∀ n, 0 < M n ∧ 0 < N n ∧ 0 < C n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∃ (A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
        (w : ℝ → WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:ℝ) ρ) ∧
        ∀ u ∈ ball (0:ℝ) ρ,
          (∀ tip side, capAreaPeriod P tip side (areaCoordinate u) =
            capAreaPeriod P tip side 1 + P.a^2*u) ∧
          (∀ f v, MetricEquation (areaPath P p (areaCoordinate u)) v f ↔ A u v = f) ∧
          (∀ f v, A u v = f ↔ v = T u f) ∧
          (∀ v, PeriodGaugeEquation u v ↔ v = w u) ∧
          ∀ n, ‖iteratedDeriv n A u‖ ≤ M n ∧ ‖iteratedDeriv n T u‖ ≤ N n ∧
            ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1) := by
  obtain ⟨r,δ,η,M,N,C,hr,hd,le,he,le',_,solve⟩ := cut_area_smooth_solve lo hi ha hb
  obtain ⟨ρ,D,hρ,size,maps,hc,hc',bd,bd'⟩ := area_parameter he
  obtain ⟨s,hs,H⟩ := small_background_scales
  obtain ⟨t,ht,h⟩ := Variational.eighth_radius_data (lt_min hr capScaleThreshold_pos)
  let L := scalarProductCost (fun i => D (i+1)) (compositeCost C D)
  refine ⟨min s t,δ,ρ,compositeCost M D,compositeCost N D,fun n => |L n|+1,
    lt_min hs ht,hd,le,hρ,size,fun n =>
      ⟨compositeCost_pos M D n,compositeCost_pos N D n,by positivity⟩,?_⟩
  intro R hit
  obtain ⟨P,a,S⟩ := H R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have small := (h R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P a S).2.1
  have red {e : ℝ} (h : min r capScaleThreshold ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have sm := red (min_le_right _ _)
  obtain ⟨p,valid,A,T,w,hA,hT,hw,spec⟩ := solve P (red (min_le_left _ _))
  obtain ⟨a1,a2⟩ := period_comp_bound (C:=M) maps hc bd hA
    (fun n b e => ((spec b e).2.2.2 n).1)
  obtain ⟨t1,t2⟩ := period_comp_bound (C:=N) maps hc bd hT
    (fun n b e => ((spec b e).2.2.2 n).2.1)
  obtain ⟨w1,w2⟩ := period_form_bound (C:=C) maps hc hc' bd bd'
    (Real.rpow_nonneg P.ha.le (ν+1)) hw (fun n b e => ((spec b e).2.2.2 n).2.2)
  refine ⟨P,a,S,p,valid,A ∘ areaCoordinate,T ∘ areaCoordinate,
    fun u => deriv areaCoordinate u • w (areaCoordinate u),a1,t1,w1,?_⟩
  intro u hu
  obtain ⟨act,inv,eq,_⟩ := spec _ (maps hu)
  have diff := (hc.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
  have sol := period_gauge_smul sm valid le (ball_subset_ball le' (maps hu)) diff
    ((eq _).mpr rfl)
  refine ⟨fun tip side => (areaCoordinate_period sm
    (ball_subset_closedBall (ball_subset_ball size hu)) tip side).2,act,inv,
    period_gauge_unique act inv sol,?_⟩
  intro n
  have major : L n ≤ |L n|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨a2 n u hu,t2 n u hu,(w2 n u hu).trans
    (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg P.ha.le _))⟩

end Ricci5.Kummer.RealGeometry
