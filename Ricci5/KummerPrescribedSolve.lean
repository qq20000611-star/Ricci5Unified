import Ricci5.KummerTargetCharts
import Ricci5.KummerCutPeriodSolve
import Ricci5.KummerPeriodPhysical

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On one marked resolution and for arbitrary prescribed positive
volume, the actual operator, its two-sided inverse and the Bianchi
correction have uniform bounds in every parameter order. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open MeasureTheory
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

set_option maxHeartbeats 4500000 in
theorem cut_prescribed_solve {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (M N C H : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧
      (∀ n, 0 < M n ∧ 0 < N n ∧ 0 < C n ∧ 0 < H n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      FixedMetricCharts hm P p δ ρ ∧
      ∃ (A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
        (w : ℝ → WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:ℝ) ρ) ∧
        ∀ u ∈ ball (0:ℝ) ρ,
          (∫ _ : Resolved, (1:ℝ) ∂prescribedMeasure hm P u) = m ∧
          (∀ f v, MetricEquation (targetCharts m P p u) v f ↔ A u v = f) ∧
          (∀ f v, A u v = f ↔ v = T u f) ∧
          (∀ v, NormalizedGaugeEquation (targetFactor m P) u v ↔ v = w u) ∧
          ∀ n, ‖iteratedDeriv n A u‖ ≤ M n ∧ ‖iteratedDeriv n T u‖ ≤ N n ∧
            ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1) ∧
            (n ≠ 0 → ‖iteratedDeriv n (targetFactor m P) u‖ ≤ H n * P.a^4) := by
  obtain ⟨r,δ,ρ,M,N,C,hr,hd,le,hρ,_,_,solve⟩ := cut_period_smooth_solve lo hi ha hb
  obtain ⟨q,η,D,hq,hη,pos,maps,hc,est⟩ := target_factor_bounds hm
  obtain ⟨s,hs,small⟩ := Variational.eighth_radius_data (lt_min hq capScaleThreshold_pos)
  refine ⟨min r s,δ,min ρ η,adjustedCost D M,adjustedCost D N,adjustedCost D C,D,
    lt_min hr hs,hd,le,lt_min hρ hη,fun n => ⟨adjustedCost_pos _ _ n,adjustedCost_pos _ _ n,
      adjustedCost_pos _ _ n,pos n⟩,?_⟩
  intro R hit
  obtain ⟨P,a,S,p,valid,A,T,w,sa,st,sw,spec⟩ := solve R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P a S).2.1
  have red {e : ℝ} (h : min q capScaleThreshold ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le h,aux.2.1.trans_le h,aux.2.2.trans_le h⟩
  obtain ⟨sr,sf,bounds⟩ := est P (red (min_le_left _ _))
  let U := ball (0:ℝ) (min ρ η)
  have sub : U ⊆ ball (0:ℝ) ρ := ball_subset_ball (min_le_left _ _)
  have sub' : U ⊆ ball (0:ℝ) η := ball_subset_ball (min_le_right _ _)
  have br := fun n u (hu : u ∈ U) => (bounds n u (sub' hu)).1
  have bf := fun n u (hu : u ∈ U) => (bounds n u (sub' hu)).2.1
  have ba := fun n u (hu : u ∈ U) => ((spec u (sub hu)).2.2.2.2 n).1
  have bt := fun n u (hu : u ∈ U) => ((spec u (sub hu)).2.2.2.2 n).2.1
  have bw := fun n u (hu : u ∈ U) => ((spec u (sub hu)).2.2.2.2 n).2.2
  have sc := red (min_le_right _ _)
  refine ⟨P,a,S,p,valid,target_charts_fixed hm sc valid le (fun _ h => maps (sub' h)),
    fun u => targetRoot m P u • A u,fun u => targetFactor m P u • T u,
    fun u => targetFactor m P u • w u,(sr.mono sub').smul (sa.mono sub),
    (sf.mono sub').smul (st.mono sub),(sf.mono sub').smul (sw.mono sub),?_⟩
  intro u hu
  obtain ⟨_,act,inv,gauge,_⟩ := spec u (sub hu)
  obtain ⟨act',inv'⟩ := metric_operators_scaled (targetFactor_pos hm P u) (A u) (T u) act inv
  have fac : (targetFactor m P u)⁻¹ = targetRoot m P u := inv_inv _
  rw [fac] at act' inv'
  have diff := (hc.contDiffAt (isOpen_ball.mem_nhds (sub' hu))).differentiableAt (by simp)
  have dc := (sf.contDiffAt (isOpen_ball.mem_nhds (sub' hu))).differentiableAt (by simp)
  refine ⟨prescribedMetric_volume hm P u,act',inv',unique_target_gauge hm sc
    valid le (maps (sub' hu)) diff dc gauge,?_⟩
  intro n
  refine ⟨factor_action_bound isOpen_ball (sr.mono sub') (sa.mono sub) br ba n u hu,
    factor_action_bound isOpen_ball (sf.mono sub') (st.mono sub) bf bt n u hu,?_,
    fun hn => ((bounds n u (sub' hu)).2.2 hn).2⟩
  have h := scalar_product_bound isOpen_ball (sf.mono sub') (sw.mono sub) bf bw n u hu
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (Real.rpow_nonneg P.ha.le _))

theorem cut_prescribed_physical {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (D : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      FixedMetricCharts hm P p δ ρ ∧
      ∃ w : ℝ → WeightedC2 P p ν α δ, ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:ℝ) ρ) ∧
        ∀ u ∈ ball (0:ℝ) ρ,
          (∫ _ : Resolved, (1:ℝ) ∂prescribedMeasure hm P u) = m ∧
          (∀ v, NormalizedGaugeEquation (targetFactor m P) u v ↔ v = w u) ∧
          ∀ n y s, s < δ →
            OnBall (fun x => iteratedDeriv n
              (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u)
              (p y).center s α (D n * P.a^(ν+1) / (radiusAt P.a y)^ν) := by
  obtain ⟨r,δ,ρ,_,_,C,_,hr,hd,le,hρ,pos,solve⟩ := cut_prescribed_solve hm lo hi ha hb
  obtain ⟨K,hk,est⟩ := iterated_physical_bound lo hd
  refine ⟨min r 1,δ,ρ,fun n => K*C n,lt_min hr one_pos,hd,le,hρ,
    fun n => mul_pos hk (pos n).2.2.1,?_⟩
  intro R hit
  obtain ⟨P,a,S,p,valid,charts,_,_,w,_,_,smooth,spec⟩ :=
    solve R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have small : P.a ≤ 1 := by
    rw [a]
    exact pow_le_one₀ hit.1.le (hit.2.le.trans (min_le_right _ _))
  refine ⟨P,a,S,p,valid,charts,w,smooth,?_⟩
  intro u hu
  obtain ⟨vol,_,_,eq,bound⟩ := spec u hu
  exact ⟨vol,eq,fun n => est small valid isOpen_ball smooth n hu (bound n).2.2.1⟩

end Ricci5.Kummer.RealGeometry
