import Ricci5.KummerMultiHorizontal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single solution with the physical Bianchi and horizontal estimates,
valid for the independent additive coordinates at specified volume.
The Ricci term is retained on the transition annuli. -/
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
theorem cut_additive_horizontal {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (C D H : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ n, 0 < C n ∧ 0 < D n ∧ 0 < H n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      AdditiveChartLaw hm P p δ ρ ∧
      ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∃ w : (Tip → ℝ) → WeightedC2 P p ν α δ,
        ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:Tip → ℝ) ρ) ∧
        ∀ u ∈ ball (0:Tip → ℝ) ρ,
          (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
            (additiveMetric hm P u)) = m ∧
          (∀ b side, markedArea (additiveMetric hm P u) b side =
            markedArea (additiveMetric hm P 0) b side + P.a^2 * u b) ∧
          (∀ v, AdditiveGaugeEquation m u h v ↔ v = w u) ∧
          (∀ y, ∀ x ∈ ball (p y).center δ, ∀ j : I,
            bianchi (additiveCharts m P p u y) (additiveHorizontal m u h (w u) y) x j =
              -∑ i, fibreRicci (additiveCharts m P p u y) x i j * additiveShift m u (w u) y x i) ∧
          ∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1) ∧
            ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y,
              (∀ s, s < δ →
                OnBall (fun x => iteratedFDeriv ℝ n
                  (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u d)
                  (p y).center s α (D n * P.a^(ν+1) / (radiusAt P.a y)^ν)) ∧
              ∀ i j, Box (closedBall (p y).center (δ/2)) (δ/2) α
                (fun x => iteratedFDeriv ℝ n
                  (fun t => additiveHorizontal m t h (w t) y x i j) u d)
                (H n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,δ,ρ,C,D,hr,hd,le,hρ,pos,solve⟩ := cut_additive_physical hm lo hi ha hb
  obtain ⟨s,σ,H,hs,hσ,hH,hor⟩ := additive_horizontal_box hm lo hi ha hb hd le C
  obtain ⟨t,τ,_,_,_,ht,hτ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨q,η,_,_,hq,hη,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨a,ha',small⟩ := Variational.eighth_radius_data
    (lt_min (lt_min hs ht) (lt_min hq capScaleThreshold_pos))
  refine ⟨min r a,δ,min (min ρ σ) (min τ η),C,D,H,lt_min hr ha',hd,le,
    lt_min (lt_min hρ hσ) (lt_min hτ hη),fun n => ⟨(pos n).1,(pos n).2,hH n⟩,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,charts,correction⟩ := solve R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {e : ℝ} (l : min (min s t) (min q capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨aux.1.trans_le l,aux.2.1.trans_le l,aux.2.2.trans_le l⟩
  have shr : min (min ρ σ) (min τ η) ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨P,pa,S,p,valid,charts.mono shr,?_⟩
  intro h hh
  obtain ⟨w,smooth,spec⟩ := correction h hh
  refine ⟨w,smooth.mono (ball_subset_ball shr),?_⟩
  intro u hu
  have sub {a : ℝ} (l : min (min ρ σ) (min τ η) ≤ a) := ball_subset_ball l hu
  obtain ⟨vol,area,eq,_,bound⟩ := spec u (sub shr)
  obtain ⟨ds,dc,_⟩ := jet P (red ((min_le_left _ _).trans (min_le_right _ _))) u
    (sub ((min_le_right _ _).trans (min_le_left _ _)))
  have hits := (inputs P (red ((min_le_right _ _).trans (min_le_left _ _))) u
    (sub ((min_le_right _ _).trans (min_le_right _ _)))).2.2.1
  have hed := hor (red ((min_le_left _ _).trans (min_le_left _ _))) valid
    (sub ((min_le_left _ _).trans (min_le_right _ _)))
    (smooth.contDiffAt (isOpen_ball.mem_nhds (sub shr))) (fun k => (bound k).1) h hh
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨vol,area,eq,additive_horizontal_residual hm sc valid le hits
    (dc.1.differentiableAt (by simp)) (ds.1.differentiableAt (by simp))
    ((eq (w u)).mpr rfl),?_⟩
  exact fun n => ⟨(bound n).1,fun d unit y => ⟨(bound n).2 d unit y,hed n d unit y⟩⟩

end Ricci5.Kummer.RealGeometry
