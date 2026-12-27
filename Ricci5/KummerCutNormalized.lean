import Ricci5.KummerPeriodScaled
import Ricci5.KummerCutPeriodSolve

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same marked cutoff family after multiplying its metric by
the reciprocal square root of its relative mass. The volume statement
uses the explicit density against the fixed Kummer reference measure.
This construction does not assume that the cutoff is Ricci flat. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open MeasureTheory

set_option maxHeartbeats 3800000 in
theorem cut_period_normalized {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (M N C H : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧
      (∀ n, 0 < M n ∧ 0 < N n ∧ 0 < C n ∧ 0 < H n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∃ (A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
        (w : ℝ → WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:ℝ) ρ) ∧
        ∀ u ∈ ball (0:ℝ) ρ,
          (∫ y, (periodFactor P u)^2 * (periodBackground P u).relativeDensity y
            ∂CapVolume.flatMeasure) = 1 ∧
          (∀ f v, MetricEquation (normalizedPeriod P p u) v f ↔ A u v = f) ∧
          (∀ f v, A u v = f ↔ v = T u f) ∧
          (∀ v, NormalizedGaugeEquation (periodFactor P) u v ↔ v = w u) ∧
          ∀ n, ‖iteratedDeriv n A u‖ ≤ M n ∧ ‖iteratedDeriv n T u‖ ≤ N n ∧
            ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1) ∧
            (n ≠ 0 → ‖iteratedDeriv n (periodFactor P) u‖ ≤ H n * P.a^4) := by
  obtain ⟨r,δ,ρ,M,N,C,hr,hd,le,hρ,_,_,solve⟩ := cut_period_smooth_solve lo hi ha hb
  obtain ⟨q,η,D,hq,hη,pos,maps,hc,est⟩ := period_factor_bounds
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
  refine ⟨P,a,S,p,valid,fun u => periodRoot P u • A u,fun u => periodFactor P u • T u,
    fun u => periodFactor P u • w u,(sr.mono sub').smul (sa.mono sub),
    (sf.mono sub').smul (st.mono sub),(sf.mono sub').smul (sw.mono sub),?_⟩
  intro u hu
  obtain ⟨_,act,inv,gauge,_⟩ := spec u (sub hu)
  obtain ⟨act',inv'⟩ := metric_operators_scaled (periodFactor_pos P u) (A u) (T u) act inv
  have fac : (periodFactor P u)⁻¹ = periodRoot P u := inv_inv _
  rw [fac] at act' inv'
  have diff := (hc.contDiffAt (isOpen_ball.mem_nhds (sub' hu))).differentiableAt (by simp)
  have dc := (sf.contDiffAt (isOpen_ball.mem_nhds (sub' hu))).differentiableAt (by simp)
  refine ⟨period_volume_one P u,act',inv',period_unique_scaled (red (min_le_right _ _))
    valid le (maps (sub' hu)) diff dc gauge,?_⟩
  intro n
  refine ⟨factor_action_bound isOpen_ball (sr.mono sub') (sa.mono sub) br ba n u hu,
    factor_action_bound isOpen_ball (sf.mono sub') (st.mono sub) bf bt n u hu,?_,
    fun hn => ((bounds n u (sub' hu)).2.2 hn).2⟩
  have h := scalar_product_bound isOpen_ball (sf.mono sub') (sw.mono sub) bf bw n u hu
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (Real.rpow_nonneg P.ha.le _))

end Ricci5.Kummer.RealGeometry
