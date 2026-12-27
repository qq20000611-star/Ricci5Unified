import Ricci5.KummerUniformAdditiveOverlap
import Ricci5.KummerCutAdditiveShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform transition germs on the same parameter ball as every mixed
estimate. All fields below are evaluated at the unique gauge solution. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open MeasureTheory DifferentialGeometry.Integral.Measure
open LocalMetric.OrthogonalSlice (fibreRicci)

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

set_option maxHeartbeats 4100000 in
theorem cut_additive_descent {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (C D H M : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ n, 0 < C n ∧ 0 < D n ∧ 0 < H n ∧ 0 < M n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      AdditiveChartLaw hm P p δ ρ ∧
      (∀ y, ∀ x ∈ ball (p y).center δ,
        ∃ z F, F x = (p z).center ∧ PatchPair P p y z F x) ∧
      UniformAdditiveOverlap m P p ν α δ ρ ∧
      ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∃ w : (Tip → ℝ) → WeightedC2 P p ν α δ,
        ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:Tip → ℝ) ρ) ∧
        ∀ u ∈ ball (0:Tip → ℝ) ρ,
          (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
            (additiveMetric hm P u)) = m ∧
          (∀ b side, markedArea (additiveMetric hm P u) b side =
            markedArea (additiveMetric hm P 0) b side + P.a^2 * u b) ∧
          (∀ v, AdditiveGaugeEquation m u h v ↔ v = w u) ∧
          AdditiveOverlapLaw m u h (w u) ∧
          (∀ y, ∀ x ∈ ball (p y).center δ, ∀ j : I,
            bianchi (additiveCharts m P p u y) (additiveHorizontal m u h (w u) y) x j =
              -∑ i, fibreRicci (additiveCharts m P p u y) x i j * additiveShift m u (w u) y x i) ∧
          ∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1) ∧
            ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y,
              (∀ s, s < δ →
                OnBall (fun x => iteratedFDeriv ℝ n
                  (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u d)
                  (p y).center s α (D n * P.a^(ν+1) / (radiusAt P.a y)^ν)) ∧
              (∀ s, 0 < s → s < δ →
                OnBall (fun x => iteratedFDeriv ℝ n
                  (fun t => additiveShift m t (w t) y x) u d)
                  (p y).center s α (M n * (P.a / radiusAt P.a y)^(ν+1))) ∧
              ∀ i j, Box (closedBall (p y).center (δ/2)) (δ/2) α
                (fun x => iteratedFDeriv ℝ n
                  (fun t => additiveHorizontal m t h (w t) y x i j) u d)
                (H n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,δ,ρ,C,D,H,M,hr,hd,le,hρ,pos,solve⟩ := cut_additive_shift hm lo hi ha hb
  obtain ⟨t,τ,_,_,_,ht,hτ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨q,η,_,_,hq,hη,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨a,ha',small⟩ := Variational.eighth_radius_data
    (lt_min ht (lt_min hq capScaleThreshold_pos))
  refine ⟨min r a,δ,min ρ (min τ η),C,D,H,M,lt_min hr ha',hd,le,
    lt_min hρ (lt_min hτ hη),pos,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,charts,correction⟩ := solve R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {e : ℝ} (l : min t (min q capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le l,aux.2.1.trans_le l,aux.2.2.trans_le l⟩
  have law : UniformAdditiveOverlap m P p ν α δ (min ρ (min τ η)) := by
    apply uniform_additive_overlap hm (red ((min_le_right _ _).trans (min_le_right _ _)))
      valid hd le
    · intro u hu
      exact (inputs P (red ((min_le_right _ _).trans (min_le_left _ _))) u
        (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu)).2.2.1
    · intro u hu
      obtain ⟨ds,dc,_⟩ := jet P (red (min_le_left _ _)) u
        (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu)
      exact ⟨dc.1.differentiableAt (by simp), ds.1.differentiableAt (by simp)⟩
  have shr := min_le_left ρ (min τ η)
  refine ⟨P,pa,S,p,valid,charts.mono shr,patch_pair_exists valid hd,law,?_⟩
  intro h hh
  obtain ⟨w,smooth,spec⟩ := correction h hh
  refine ⟨w,smooth.mono (ball_subset_ball shr),?_⟩
  intro u hu
  obtain ⟨vol,area,eq,ric,bound⟩ := spec u (ball_subset_ball shr hu)
  exact ⟨vol,area,eq,law.at_parameter hu h (w u),ric,bound⟩

end Ricci5.Kummer.RealGeometry
