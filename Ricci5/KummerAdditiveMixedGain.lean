import Ricci5.KummerAreaMixedSolution
import Ricci5.KummerCutAdditiveShift
import Ricci5.KummerTipDirection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint estimates for the actual additive equation in the fixed
marking. The same neighbourhood works at every pair of derivative orders. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
set_option synthInstance.maxSize 8192

set_option maxHeartbeats 4000000 in
theorem additive_mixed_gain {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (B : ℕ → ℝ) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ k n : ℕ, ∃ s C : ℝ,
      0 < s ∧ s < δ/2 ∧ 0 < C ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
        {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u h : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0 : Tip → ℝ) ρ →
      ‖h‖ ≤ 1 → ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ᶠ v in 𝓝 u, AdditiveGaugeEquation m v h (w v)) →
      (∀ i, ‖iteratedFDeriv ℝ i w u‖ ≤ B i * P.a^(ν+1)) →
      ∀ y, Mixed (closedBall (p y).center s) α k u n
        (jetFamily (weightedRead y) w) (C * P.a^(ν+1)) := by
  obtain ⟨t,τ,D,G,_,ht,hτ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨a,σ,_,_,hp,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨r,hr,get⟩ := area_mixed_solution lo hi hd le ha hb B
  refine ⟨min (min t a) (min r capScaleThreshold),min τ σ,
    lt_min (lt_min ht hp) (lt_min hr capScaleThreshold_pos),lt_min hτ hσ,?_⟩
  intro k n
  obtain ⟨D',dp,du⟩ := finite_order_majorant D (n+1)
  obtain ⟨G',_,gu⟩ := finite_order_majorant G n
  obtain ⟨s,C,hs,lt,hc,gain⟩ := get k n D' G' dp.le
  refine ⟨s,C,hs,lt,hc,?_⟩
  intro P p w u h sm valid hu hh hw eq bw y
  have red {e : ℝ} (l : min (min t a) (min r capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le l,sm.2.1.trans_le l,sm.2.2.trans_le l⟩
  have cap := red ((min_le_right _ _).trans (min_le_right _ _))
  have data (v) (hv : v ∈ ball (0:Tip → ℝ) (min τ σ)) :=
    jet P (red ((min_le_left _ _).trans (min_le_left _ _))) v
      (ball_subset_ball (min_le_left τ σ) hv)
  have hits (v) (hv : v ∈ ball (0:Tip → ℝ) (min τ σ)) :=
    (inputs P (red ((min_le_left _ _).trans (min_le_right _ _))) v
      (ball_subset_ball (min_le_right τ σ) hv)).2.2.1
  obtain ⟨ds,dc,_⟩ := data u hu
  obtain ⟨sc,sl,est⟩ := tip_direction_bounds ds.1 ds.2 hh (tipAt y)
  refine gain (u:=u) (c:=fun v => additiveScales m P v (tipAt y)) (f:=additiveFactor m P) (l:=fun v => fderiv ℝ (additiveScales m P) v h (tipAt y)) (red ((min_le_right _ _).trans (min_le_left _ _))) valid y
    (hits u hu (tipAt y)) sc dc.1 sl hw (fun i hi => (est i).1.trans (du i (by omega)))
    (fun i hi => (dc.2 i).trans (gu i hi))
    (fun i hi => (est i).2.trans (du _ (by omega))) bw ?_
  filter_upwards [eq,isOpen_ball.mem_nhds hu] with v ev hv
  intro x hx
  have he := ev y x hx
  unfold additiveCharts scaledCharts TipBianchiRow at he
  rw [rough_smul_metric _ _ _ (additiveFactor_pos hm P v),
    inv_smul_eq_iff₀ (additiveFactor_pos hm P v).ne'] at he
  have rate := tip_bianchi_rate (ν:=ν) cap valid le (hits v hv) (additiveFactor_pos hm P v)
    ((data v hv).2.1.1.differentiableAt (by simp)) ((data v hv).1.1.differentiableAt (by simp))
    h y x hx
  rw [rate,smul_smul] at he
  exact he

end Ricci5.Kummer.RealGeometry
