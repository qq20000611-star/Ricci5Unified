import Ricci5.KummerPeriodShiftBound
import Ricci5.KummerTargetCharts
import Ricci5.KummerCutPeriodSolve
import Ricci5.KummerNormalizedShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual correction vector for the prescribed volume metric.
Its coordinate size loses one factor of the local length scale.
The complete family uses a common chart and interval for all orders. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 4200000 in
theorem cut_prescribed_shift {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (D : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      FixedMetricCharts hm P p δ ρ ∧ AreaTransitions P p ν α δ ∧
      ∃ w : ℝ → WeightedC2 P p ν α δ, ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:ℝ) ρ) ∧
        ∀ u ∈ ball (0:ℝ) ρ,
          (∀ v, NormalizedGaugeEquation (targetFactor m P) u v ↔ v = w u) ∧
          ∀ n y s, 0 < s → s < δ →
            OnBall (fun x => iteratedDeriv n
              (fun t => normalizedShift (targetFactor m P) t (w t) y x) u)
              (p y).center s α (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,δ,ρ,_,_,C,hr,hd,le,hρ,_,_,solve⟩ := cut_period_smooth_solve lo hi ha hb
  obtain ⟨q,η,_,hq,hη,_,maps,hc,est⟩ := target_factor_bounds hm
  obtain ⟨a,τ,D,ha',ht,pos,sh⟩ := period_shift_bound lo ha hb hd le C
  let b := min q (min a capScaleThreshold)
  obtain ⟨s,hs,small⟩ := Variational.eighth_radius_data
    (lt_min hq (lt_min ha' capScaleThreshold_pos))
  refine ⟨min r s,δ,min ρ (min η τ),D,lt_min hr hs,hd,le,lt_min hρ (lt_min hη ht),pos,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,_,_,w,_,_,sw,spec⟩ := solve R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {e : ℝ} (h : b ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le h,aux.2.1.trans_le h,aux.2.2.trans_le h⟩
  obtain ⟨_,sf,_⟩ := est P (red (min_le_left _ _))
  have sm := red ((min_le_right _ _).trans (min_le_right _ _))
  have sc := red ((min_le_right _ _).trans (min_le_left _ _))
  let U := ball (0:ℝ) (min ρ (min η τ))
  have sub : U ⊆ ball (0:ℝ) ρ := ball_subset_ball (min_le_left _ _)
  have sub' : U ⊆ ball (0:ℝ) η :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have sub'' : U ⊆ ball (0:ℝ) τ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have map : MapsTo areaCoordinate U (ball (1:ℝ) (1/2)) := fun _ h => maps (sub' h)
  have reg := fun c (hc : c ∈ ball (1:ℝ) (1/2)) => areaPath_regular_at sm valid le hc
  refine ⟨P,pa,S,p,valid,target_charts_fixed hm sm valid le map,
    area_transitions sm hd le valid reg ν α,fun u => targetFactor m P u • w u,
    (sf.mono sub').smul (sw.mono sub),?_⟩
  intro u hu
  obtain ⟨_,_,_,gauge,bounds⟩ := spec u (sub hu)
  have diff := (hc.contDiffAt (isOpen_ball.mem_nhds (sub' hu))).differentiableAt (by simp)
  have dc := (sf.contDiffAt (isOpen_ball.mem_nhds (sub' hu))).differentiableAt (by simp)
  refine ⟨unique_target_gauge hm sm valid le (map hu) diff dc gauge,?_⟩
  intro n y σ hσ hδ
  have bound := sh sc valid isOpen_ball sw u (sub hu) (sub'' hu)
    (fun i => (bounds i).2.2) n y σ hσ hδ
  apply bound.of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hδ hx)] with z hz
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_ball.mem_nhds hu] with t h
  exact normalized_shift_eq sm valid le (map h) (targetFactor_pos hm P t) (w t) y z hz

end Ricci5.Kummer.RealGeometry
