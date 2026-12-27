import Ricci5.KummerCutAdditiveDescent
import Ricci5.KummerAdditiveJetOverlap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same correction, with all mixed parameter jets descending
on interior half-balls, and all original quantitative conclusions. -/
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
theorem cut_additive_jet_descent {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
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
        AdditiveJetOverlap m ρ h w ∧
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
  obtain ⟨r,δ,ρ,C,D,H,M,hr,hd,le,hρ,pos,solve⟩ := cut_additive_descent hm lo hi ha hb
  obtain ⟨s,σ,hs,hσ,vec⟩ := additive_shift_smooth (ν:=ν) hm ha hb hd le
  obtain ⟨t,τ,ht,hτ,hor⟩ := additive_horizontal_smooth hm lo ha hb hd le C
  obtain ⟨a,ha',small⟩ := Variational.eighth_radius_data (lt_min hs ht)
  refine ⟨min r a,δ,min ρ (min σ τ),C,D,H,M,lt_min hr ha',hd,le,
    lt_min hρ (lt_min hσ hτ),pos,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,charts,pairs,law,correction⟩ := solve R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {e : ℝ} (l : min s t ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le l,aux.2.1.trans_le l,aux.2.2.trans_le l⟩
  have shr := min_le_left ρ (min σ τ)
  refine ⟨P,pa,S,p,valid,charts.mono shr,pairs,law.mono shr,?_⟩
  intro h hh
  obtain ⟨w,smooth,spec⟩ := correction h hh
  refine ⟨w,smooth.mono (ball_subset_ball shr),(law.mono shr).jets hd h w ?_,
    fun u hu => spec u (ball_subset_ball shr hu)⟩
  intro u hu y x hx
  have hu' := ball_subset_ball shr hu
  have hw := smooth.contDiffAt (isOpen_ball.mem_nhds hu')
  obtain ⟨_,_,_,_,_,bound⟩ := spec u hu'
  have sub {e : ℝ} (l : min ρ (min σ τ) ≤ e) := ball_subset_ball l hu
  refine ⟨vec (red (min_le_left _ _)) valid
    (sub ((min_le_right _ _).trans (min_le_left _ _))) hw y x
    (ball_subset_ball (half_lt_self hd).le hx),?_⟩
  exact hor (red (min_le_right _ _)) valid
    (sub ((min_le_right _ _).trans (min_le_right _ _))) hw (fun n => (bound n).1)
    h y x (ball_subset_closedBall hx)

end Ricci5.Kummer.RealGeometry
