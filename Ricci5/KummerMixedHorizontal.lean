import Ricci5.KummerMixedGradient
import Ricci5.KummerMixedMetricRate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The horizontal tensor on the cut family, with the weight in the
physical Bianchi estimate. No vanishing of the cut Ricci tensor is used. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice GaugeWeight
set_option synthInstance.maxSize 8192

set_option maxHeartbeats 3500000 in
theorem mixed_horizontal {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ k n : ℕ, ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
        {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ} {s : ℝ},
      SmallScale P r → P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      u ∈ ball (0 : Tip → ℝ) ρ → s ≤ δ/2 → ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∀ y,
      Mixed (closedBall (p y).center s) α k u n
        (jetFamily (weightedRead y) w) (C * P.a^(ν+1)) →
      ∀ i j, Mixed (closedBall (p y).center s) α k u n
        (fun x v => additiveHorizontal m v h (w v) y x i j)
        (M*(P.a/radiusAt P.a y)^(ν+1)) := by
  obtain ⟨a,σ,_,_,hp,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨t,τ,ht,hτ,rate⟩ := mixed_metric_rate hm hd le ha hb
  obtain ⟨r,ρ,hr,hρ,grad⟩ := mixed_gradient hm lo ha hb hd le
  refine ⟨min (min t a) (min r capScaleThreshold),min (min τ σ) ρ,
    lt_min (lt_min ht hp) (lt_min hr capScaleThreshold_pos),lt_min (lt_min hτ hσ) hρ,?_⟩
  intro k n C cp
  obtain ⟨D,dp,R⟩ := rate k n
  obtain ⟨G,gp,F⟩ := grad k n
  refine ⟨D+(G*C+G*C),by positivity,?_⟩
  intro P p w u s sm pa valid hu sub h hh y ctrl i j
  have red {e : ℝ} (l : min (min t a) (min r capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le l,sm.2.1.trans_le l,sm.2.2.trans_le l⟩
  have cap := red ((min_le_right _ _).trans (min_le_right _ _))
  have hits (v) (hv : v ∈ ball (0:Tip → ℝ) σ) :=
    (inputs P (red ((min_le_left _ _).trans (min_le_right _ _))) v hv).2.2.1
  have hu' := ball_subset_ball (min_le_left (min τ σ) ρ) hu
  have T := R (red ((min_le_left _ _).trans (min_le_left _ _))) valid u
    (ball_subset_ball (min_le_left τ σ) hu') h hh y i j
  have A := F (red ((min_le_right _ _).trans (min_le_left _ _))) pa valid
    (ball_subset_ball (min_le_right _ _) hu) sub y ctrl
  have low := radius_lower P.ha y
  have hr' := P.ha.trans_le low
  have pow : (P.a/radiusAt P.a y)^4 ≤ (P.a/radiusAt P.a y)^(ν+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos P.ha hr') ((div_le_one hr').mpr low)
      (by norm_num; linarith)
  have T' := T.mono (closedBall_subset_closedBall sub) (mul_le_mul_of_nonneg_left pow dp.le)
  rw [add_mul,add_mul]
  apply (T'.add ((A i j).add (A j i)).neg).congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (sub.trans_lt (half_lt_self hd)) hx)]
    with z hz
  filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (min_le_right τ σ) hu')] with b hb'
  rw [additive_horizontal_components hm cap valid le (hits b hb') h (w b) y z hz,sub_eq_add_neg]
  rfl

end Ricci5.Kummer.RealGeometry
