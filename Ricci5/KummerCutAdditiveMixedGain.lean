import Ricci5.KummerCutAdditiveJetDescent
import Ricci5.KummerAdditiveMixedGain
import Ricci5.KummerMixedPhysical

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mixed estimates for the physical covector of one unique correction.
The local radius may depend on the order. The Ricci error is retained. -/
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

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4100000 in
theorem cut_additive_mixed_gain {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (s L : ℕ → ℕ → ℝ) (C D H M : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ k n, 0 < s k n ∧ s k n < δ/2 ∧ 0 < L k n) ∧
      (∀ n, 0 < C n ∧ 0 < D n ∧ 0 < H n ∧ 0 < M n) ∧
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
          (∀ k n, ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y,
            ContDiffOn ℝ (k+2 : ℕ) (physicalDerivative w u d y)
              (ball (p y).center (s k n)) ∧
            Spatial.Control (closedBall (p y).center (s k n)) α k
              (fullJet (physicalDerivative w u d y))
              (L k n * P.a^(ν+1) / (radiusAt P.a y)^ν)) ∧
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
  obtain ⟨r,δ,ρ,C,D,H,M,hr,hd,le,hρ,pos,solve⟩ := cut_additive_jet_descent hm lo hi ha hb
  obtain ⟨t,τ,ht,hτ,all⟩ := additive_mixed_gain hm lo hi ha hb hd le C
  choose s L hs lt hl gain using all
  obtain ⟨K,kp,phys⟩ := mixed_physical lo ha hd
  obtain ⟨a,ha',small⟩ := Variational.eighth_radius_data ht
  refine ⟨min r a,δ,min ρ τ,s,(fun k n => K*L k n),C,D,H,M,lt_min hr ha',hd,le,lt_min hρ hτ,fun k n => ⟨hs k n,lt k n,mul_pos kp (hl k n)⟩,pos,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,charts,pairs,law,correction⟩ := solve R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2
  have shr := min_le_left ρ τ
  refine ⟨P,pa,S,p,valid,charts.mono shr,pairs,law.mono shr,?_⟩
  intro h hh
  obtain ⟨w,smooth,jets,spec⟩ := correction h hh
  refine ⟨w,smooth.mono (ball_subset_ball shr),?_,?_⟩
  · intro y x hx z F hy tr
    filter_upwards [jets y x hx z F hy tr] with r hr'
    exact fun u hu => hr' u (ball_subset_ball shr hu)
  intro u hu
  obtain ⟨vol,area,eq,overlap,ric,bound⟩ := spec u (ball_subset_ball shr hu)
  refine ⟨vol,area,eq,overlap,ric,?_,bound⟩
  intro k n d unit y
  have hit' := ball_subset_ball shr hu
  have germ : ∀ᶠ v in 𝓝 u, AdditiveGaugeEquation m v h (w v) := by
    filter_upwards [isOpen_ball.mem_nhds hit'] with v hv
    exact ((spec v hv).2.2.1 (w v)).mpr rfl
  have ctrl := gain k n aux.1 valid (ball_subset_ball (min_le_right ρ τ) hu) hh
    (smooth.contDiffAt (isOpen_ball.mem_nhds hit')) germ (fun i => (bound i).1) y
  exact phys aux.2.1 valid isOpen_ball smooth hit' ((lt k n).trans (half_lt_self hd)) ctrl d unit

end Ricci5.Kummer.RealGeometry
