import Ricci5.KummerNormalizedShiftBox
import Ricci5.KummerHorizontalBox
import Ricci5.KummerPrescribedSolve

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint estimate on one fixed atlas, with the same normalized
metric, solution and parameter interval for the operator and both
geometric fields. No Einstein identity is used on the cutoff annulus. -/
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

set_option maxHeartbeats 5400000 in
theorem cut_prescribed_horizontal {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (M N C D L : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧
      (∀ n, 0 < M n ∧ 0 < N n ∧ 0 < C n ∧ 0 < D n ∧ 0 < L n) ∧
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
            (∀ y s, 0 < s → s < δ →
              OnBall (fun x => iteratedDeriv n
                (fun t => normalizedShift (targetFactor m P) t (w t) y x) u)
                (p y).center s α (D n * (P.a / radiusAt P.a y)^(ν+1))) ∧
            ∀ y i j, Box (closedBall (p y).center (δ/2)) (δ/2) α
              (fun x => iteratedDeriv n
                (fun t => normalizedHorizontal (targetFactor m P) t (w t) y x i j) u)
              (L n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,δ,ρ,M,N,C,_,hr,hd,le,hρ,pos,solve⟩ := cut_prescribed_solve hm lo hi ha hb
  obtain ⟨q,η,H,hq,hη,hH,maps,_,fac⟩ := target_factor_bounds hm
  obtain ⟨a,σ,D,h₁,hσ,hD,shift⟩ := normalized_shift_bound lo ha hb hd le C H
  obtain ⟨b,τ,L,h₂,hτ,hL,hor⟩ := period_horizontal_box lo hi ha hb hd le C H hH
  let e := min (min q capScaleThreshold) (min a b)
  obtain ⟨s,hs,small⟩ := Variational.eighth_radius_data
    (lt_min (lt_min hq capScaleThreshold_pos) (lt_min h₁ h₂))
  let d := min (min ρ η) (min σ τ)
  refine ⟨min r s,δ,d,M,N,C,D,L,lt_min hr hs,hd,le,
    lt_min (lt_min hρ hη) (lt_min hσ hτ),fun n =>
    ⟨(pos n).1,(pos n).2.1,(pos n).2.2.1,hD n,hL n⟩,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,_,A,T,w,sa,st,sw,spec⟩ :=
    solve R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {z : ℝ} (h : e ≤ z) : SmallScale P z :=
    ⟨aux.1.trans_le h,aux.2.1.trans_le h,aux.2.2.trans_le h⟩
  obtain ⟨sr,sf,jets⟩ := fac P (red ((min_le_left _ _).trans (min_le_left _ _)))
  have sm := red ((min_le_left _ _).trans (min_le_right _ _))
  have sh := red ((min_le_right _ _).trans (min_le_left _ _))
  have sk := red ((min_le_right _ _).trans (min_le_right _ _))
  let U := ball (0:ℝ) d
  have sub : U ⊆ ball (0:ℝ) ρ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have sub' : U ⊆ ball (0:ℝ) η := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have subV : U ⊆ ball (0:ℝ) σ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have subK : U ⊆ ball (0:ℝ) τ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have map : MapsTo areaCoordinate U (ball (1:ℝ) (1/2)) := fun _ h => maps (sub' h)
  have bw := fun n t (ht : t ∈ U) => ((spec t (sub ht)).2.2.2.2 n).2.2.1
  have inv : (fun b => (targetFactor m P b)⁻¹) = targetRoot m P := funext fun _ => inv_inv _
  have sv := sr.mono sub'
  have bv := fun n t (ht : t ∈ U) => (jets n t (sub' ht)).1
  rw [← inv] at sv bv
  have v := shift (c:=targetFactor m P) sh valid isOpen_ball (sw.mono sub) sv
    (fun t _ => targetFactor_pos hm P t) map bw bv
  refine ⟨P,pa,S,p,valid,target_charts_fixed hm sm valid le map,A,T,w,
    sa.mono sub,st.mono sub,sw.mono sub,?_⟩
  intro u hu
  obtain ⟨vol,act,invA,gauge,bd⟩ := spec u (sub hu)
  have near : ∀ᶠ t in 𝓝 u, areaCoordinate t ∈ ball (1:ℝ) (1/2) ∧ 0 < targetFactor m P t := by
    filter_upwards [isOpen_ball.mem_nhds hu] with t ht
    exact ⟨map ht,targetFactor_pos hm P t⟩
  have k := hor sk valid (subK hu) near (sw.contDiffAt (isOpen_ball.mem_nhds (sub hu)))
    (sf.contDiffAt (isOpen_ball.mem_nhds (sub' hu))) (fun n => bw n u hu)
    (fun n => ⟨(jets n u (sub' hu)).2.1,fun hn => ((jets n u (sub' hu)).2.2 hn).2⟩)
  exact ⟨vol,act,invA,gauge,fun n =>
    ⟨(bd n).1,(bd n).2.1,bw n u hu,v u hu (subV hu) n,k n⟩⟩

end Ricci5.Kummer.RealGeometry
