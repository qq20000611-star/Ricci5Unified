import Ricci5.KummerSmoothJetDescent
import Ricci5.KummerMixedShift
import Ricci5.KummerMixedHorizontal
import Ricci5.KummerCutAdditiveJetDescent
import Ricci5.KummerAdditiveMixedGain
import Ricci5.KummerMixedPhysical

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All mixed estimates on the same atlas and parameter ball for the unique
cut correction, the associated shift and the horizontal tensor.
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
set_option maxHeartbeats 6000000 in
theorem cut_additive_all_orders {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (s L V T : ℕ → ℕ → ℝ) (C D H M : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ k n, 0 < s k n ∧ s k n < δ/2 ∧ 0 < L k n ∧ 0 < V k n ∧ 0 < T k n) ∧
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
          SmoothSpatialJets m u h w ∧
          (∀ k n, ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y,
            ContDiffOn ℝ (k+2 : ℕ) (physicalDerivative w u d y)
              (ball (p y).center (s k n)) ∧
            Spatial.Control (closedBall (p y).center (s k n)) α k
              (fullJet (physicalDerivative w u d y))
              (L k n * P.a^(ν+1) / (radiusAt P.a y)^ν) ∧
            (let field := fun x => iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) y x) u d
             ContDiffOn ℝ k field (ball (p y).center (s k n)) ∧
             Spatial.Control (closedBall (p y).center (s k n)) α k field
               (V k n * (P.a / radiusAt P.a y)^(ν+1))) ∧
            ∀ i j, let tensor := fun x => iteratedFDeriv ℝ n
                       (fun v => additiveHorizontal m v h (w v) y x i j) u d
                   ContDiffOn ℝ k tensor (ball (p y).center (s k n)) ∧
                   Spatial.Control (closedBall (p y).center (s k n)) α k tensor
                     (T k n * (P.a / radiusAt P.a y)^(ν+1))) ∧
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
  obtain ⟨b,σ,bp,hσ,vect⟩ := mixed_shift hm lo ha hb hd le
  obtain ⟨e,η,ep,hη,tens⟩ := mixed_horizontal hm lo hi ha hb hd le
  choose V vp raise using vect
  choose T tp horizontal using fun k n => tens k n (L k n) (hl k n)
  obtain ⟨a,ha',small⟩ := Variational.eighth_radius_data (lt_min ht (lt_min bp ep))
  let θ := min τ (min σ η)
  have θp : 0 < θ := lt_min hτ (lt_min hσ hη)
  refine ⟨min r a,δ,min ρ θ,s,(fun k n => K*L k n),(fun k n => V k n*L k n),T,
    C,D,H,M,lt_min hr ha',hd,le,lt_min hρ θp,
    fun k n => ⟨hs k n,lt k n,mul_pos kp (hl k n),mul_pos (vp k n) (hl k n),tp k n⟩,pos,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,charts,pairs,law,correction⟩ := solve R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2
  have red {x : ℝ} (l : min t (min b e) ≤ x) : SmallScale P x :=
    ⟨aux.1.1.trans_le l,aux.1.2.1.trans_le l,aux.1.2.2.trans_le l⟩
  have shr := min_le_left ρ θ
  refine ⟨P,pa,S,p,valid,charts.mono shr,pairs,law.mono shr,?_⟩
  intro h hh
  obtain ⟨w,smooth,jets,spec⟩ := correction h hh
  refine ⟨w,smooth.mono (ball_subset_ball shr),?_,?_⟩
  · intro y x hx z F hy tr
    filter_upwards [jets y x hx z F hy tr] with r hr'
    exact fun u hu => hr' u (ball_subset_ball shr hu)
  intro u hu
  obtain ⟨vol,area,eq,overlap,ric,bound⟩ := spec u (ball_subset_ball shr hu)
  refine ⟨vol,area,eq,overlap,ric,?_⟩
  refine (fun higher => And.intro ?_ (And.intro higher bound)) ?_
  · apply jets.spatial_smooth valid hd (ball_subset_ball shr hu)
    intro k n d unit y
    obtain ⟨_,_,vec,ten⟩ := higher k n d unit y
    have nb := isOpen_ball.mem_nhds (mem_ball_self (x:=(p y).center) (hs k n))
    exact ⟨vec.1.contDiffAt nb,fun i j => (ten i j).1.contDiffAt nb⟩
  intro k n d unit y
  have hit' := ball_subset_ball shr hu
  have germ : ∀ᶠ v in 𝓝 u, AdditiveGaugeEquation m v h (w v) := by
    filter_upwards [isOpen_ball.mem_nhds hit'] with v hv
    exact ((spec v hv).2.2.1 (w v)).mpr rfl
  have inner := ball_subset_ball (min_le_right ρ θ) hu
  have both := ball_subset_ball (min_le_right τ (min σ η)) inner
  have ctrl := gain k n (red (min_le_left _ _)) valid (ball_subset_ball (min_le_left _ _) inner) hh
    (smooth.contDiffAt (isOpen_ball.mem_nhds hit')) germ (fun i => (bound i).1) y
  obtain ⟨reg,est⟩ := phys aux.2.1 valid isOpen_ball smooth hit'
    ((lt k n).trans (half_lt_self hd)) ctrl d unit
  have vec := raise k n (red ((min_le_right _ _).trans (min_le_left _ _))) aux.2.1 valid
    (ball_subset_ball (min_le_left _ _) both) (lt k n).le y ctrl
  have ten := horizontal k n (red ((min_le_right _ _).trans (min_le_right _ _))) aux.2.1 valid
    (ball_subset_ball (min_le_right _ _) both) (lt k n).le h hh y ctrl
  have shift := vec.eval d unit
  refine ⟨reg,est,⟨shift.regular ha,shift⟩,?_⟩
  intro i j
  have Kij := (ten i j).eval d unit
  exact ⟨Kij.regular ha,Kij⟩

end Ricci5.Kummer.RealGeometry
