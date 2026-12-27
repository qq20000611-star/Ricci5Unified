import Ricci5.KummerAreaHorizontal
import Ricci5.KummerAreaLieBound
import Ricci5.KummerAreaRaiseBound
import Ricci5.KummerChartGaugeBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2 at order zero on the truncated radial family. All constants and
parameter intervals are fixed before the background. The vector is in
normalized coordinates, so a physical vector of size B appears as B/s. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open LocalMetric.OrthogonalSlice (fibreRicci)

set_option maxHeartbeats 2500000 in
theorem cut_area_horizontal {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ η C D L : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < η ∧ 0 < C ∧ 0 < D ∧ 0 < L ∧
      ∀ P : BackgroundScale, SmallScale P r →
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧ AreaTransitions P p ν α δ ∧
      ∀ b ∈ closedBall (1:ℝ) η, ∃ w : WeightedC2 P p ν α δ,
        (∀ v : WeightedC2 P p ν α δ, RadialGaugeEquation b v ↔ v = w) ∧
        ‖w‖ ≤ C * P.a^(ν+1) ∧
        (∀ y s, 0 < s → s < δ →
          OnBall (areaShift b w y) (p y).center s α (D*(P.a/radiusAt P.a y)^(ν+1))) ∧
        (∀ y i j, Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => areaHorizontal b w y x i j) (L*(P.a/radiusAt P.a y)^(ν+1))) ∧
        ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
          bianchi (areaPath P p b y) (areaHorizontal b w y) x j =
            -∑ i, fibreRicci (areaPath P p b y) x i j * areaShift b w y x i := by
  obtain ⟨r,δ,η,C,_,hr,hd,le,hη,hC,_,solve⟩ := cut_area_gauge lo hi ha hb
  obtain ⟨t,_,_,ht,_,_,metric⟩ := area_metric_bounds ha hb hd le
  obtain ⟨m,H,hm,hH,raise⟩ := area_raise_bound ha hb hd le
  obtain ⟨s,K,hs,hK,lie⟩ := area_lie_bound ha hb hd le
  obtain ⟨u,J,hu,hJ,rate⟩ := area_rate_holder hi ha hb hd le
  obtain ⟨M,hM,weight⟩ := chartGauge_bound lo hd
  let R := min (min (min r t) (min m s)) (min u (min capScaleThreshold 1))
  have hR : 0 < R := lt_min (lt_min (lt_min hr ht) (lt_min hm hs))
    (lt_min hu (lt_min capScaleThreshold_pos one_pos))
  refine ⟨R,δ,min η (1/4),C,H*(M*C),J+K*(M*C),hR,hd,le,
    lt_min hη (by norm_num),hC,by positivity,by positivity,?_⟩
  intro P small
  have red {a : ℝ} (h : R ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have h1 : R ≤ min r t := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : R ≤ min m s := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : R ≤ min u (min capScaleThreshold 1) := min_le_right _ _
  have h4 := h3.trans (min_le_right _ _)
  have sc := red (h4.trans (min_le_left _ _))
  obtain ⟨p,valid,base⟩ := solve P (red (h1.trans (min_le_left _ _)))
  have near := (metric (red (h1.trans (min_le_right _ _))) valid).1
  have reg := fun c (hc : c ∈ ball (1:ℝ) (1/2)) =>
    (near c (ball_subset_closedBall hc) (dist c 1) le_rfl).regular
  refine ⟨p,valid,area_transitions sc hd le valid reg ν α,?_⟩
  intro b hit
  have int : b ∈ ball (1:ℝ) (1/2) :=
    closedBall_subset_ball ((min_le_right η (1/4)).trans_lt (by norm_num)) hit
  obtain ⟨w,uniq,bound,_,_⟩ := base b (closedBall_subset_closedBall (min_le_left _ _) hit)
  have field := weight (red (h4.trans (min_le_right _ _))).1.le valid w bound
  refine ⟨w,uniq,bound,?_,?_,?_⟩
  · intro y a ha' ha''
    rw [mul_assoc H]
    exact raise (red (h2.trans (min_le_left _ _))) valid b (ball_subset_closedBall int)
      y ha' ha'' (field y a ha'')
  · intro y i j
    have v := rate (red (h3.trans (min_le_left _ _))) (valid y) b int i j
    have l := lie (red (h2.trans (min_le_right _ _))) valid b (ball_subset_closedBall int)
      y (field y _ (half_lt_self hd)) i j
    rw [add_mul,mul_assoc K]
    exact v.sub l (half_pos hd).le
  · intro y x hx j
    exact area_horizontal_residual sc le int ((uniq w).mpr rfl) (valid y) hx (reg b int y x hx) j

end Ricci5.Kummer.RealGeometry
