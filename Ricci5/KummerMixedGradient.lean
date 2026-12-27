import Ricci5.KummerMixedGradRow
import Ricci5.KummerMixedChartUnits
import Ricci5.KummerAdditiveRaiseEq
import Ricci5.KummerAdditiveData
import Ricci5.KummerTipDirection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All mixed derivatives of the covariant gradient of the chart covector. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice GaugeWeight
set_option synthInstance.maxSize 8192
local instance mgrow1 : NormedAddCommGroup FullJet := inferInstance
local instance mgrow2 : NormedSpace ℝ FullJet := inferInstance
local instance mgrow3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance mgrow4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 4200000 in
theorem mixed_gradient {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ k n : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
        {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ} {s C : ℝ},
      SmallScale P r → P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      u ∈ ball (0 : Tip → ℝ) ρ → s ≤ δ/2 → ∀ y,
      Mixed (closedBall (p y).center s) α k u n
        (jetFamily (weightedRead y) w) (C * P.a^(ν+1)) →
      ∀ i j, Mixed (closedBall (p y).center s) α k u n (fun x v =>
        gradOne (tipwisePath P p (additiveScales m P v) y) (chartGauge (w v) y) x i j)
        (M*C*(P.a/radiusAt P.a y)^(ν+1)) := by
  obtain ⟨t,τ,D,_,_,ht,hτ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨a,σ,_,_,hp,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨r,hr,get⟩ := mixed_grad_row ha hb hd le
  obtain ⟨K,kp,units⟩ := mixed_chart_units (α:=α) lo hd
  refine ⟨min (min t a) (min r capScaleThreshold),min τ σ,
    lt_min (lt_min ht hp) (lt_min hr capScaleThreshold_pos),lt_min hτ hσ,?_⟩
  intro k n
  obtain ⟨D',dp,du⟩ := finite_order_majorant D n
  obtain ⟨L,lp,rows⟩ := get k n D' dp.le
  refine ⟨2^n*(2^(k+1)*L*K),by positivity,?_⟩
  intro P p w u s C sm pa valid hu sub y ctrl i j
  have red {e : ℝ} (l : min (min t a) (min r capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le l,sm.2.1.trans_le l,sm.2.2.trans_le l⟩
  have cap := red ((min_le_right _ _).trans (min_le_right _ _))
  have hits (v) (hv : v ∈ ball (0:Tip → ℝ) (min τ σ)) :=
    (inputs P (red ((min_le_left _ _).trans (min_le_right _ _))) v
      (ball_subset_ball (min_le_right τ σ) hv)).2.2.1
  obtain ⟨ds,_,_⟩ := jet P (red ((min_le_left _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left τ σ) hu)
  obtain ⟨sc,_,est⟩ := tip_direction_bounds (h:=0) ds.1 ds.2 (by simp) (tipAt y)
  have A := rows (u:=u) (c:=fun v => additiveScales m P v (tipAt y)) (red ((min_le_right _ _).trans (min_le_left _ _))) valid y (hits u hu (tipAt y))
    sc (fun l hl => (est l).1.trans (du l hl)) i j
  have v := units pa (valid y) ctrl
  have prod := (A.mono (closedBall_subset_closedBall sub) le_rfl).row v
  simp only [mul_assoc] at prod ⊢
  apply prod.congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (sub.trans_lt (half_lt_self hd)) hx)]
    with z hz
  filter_upwards [isOpen_ball.mem_nhds hu] with b hb'
  have germ : areaProfile (additiveScales m P b (tipAt y),areaLabel P (p y)) =ᶠ[𝓝 z]
      tipwisePath P p (additiveScales m P b) y := by
    filter_upwards [isOpen_ball.mem_nhds hz] with a ha'
    exact areaPath_eq cap valid le (ball_subset_closedBall (hits b hb' (tipAt y))) y ha'
  exact (gradRow_apply germ ((chartGauge_regular (w b) y hz).differentiableAt
    (by norm_num)) i j).symm

end Ricci5.Kummer.RealGeometry
