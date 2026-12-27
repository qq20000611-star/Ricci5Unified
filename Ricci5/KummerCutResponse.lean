import Ricci5.KummerAdditiveGraph
import Ricci5.KummerCutAdditiveAllOrders
import Ricci5.KummerResponseShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An operator-valued solution on the cut Kummer space. Its domain
is the full tangent space of the marked-area parameters. -/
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

local notation "∞" => (⊤ : ℕ∞)
set_option synthInstance.maxSize 8192

structure CutResponse {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    {p : Resolved → SchauderPatch} {ν α δ : ℝ} (ρ C : ℝ)
    (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ) : Prop where
  valid : ∀ y, (p y).valid P y δ
  radius : 0 < δ
  size : δ ≤ 1/4
  small : SmallScale P capScaleThreshold
  charts : AdditiveChartLaw hm P p δ ρ
  smooth : ContDiffOn ℝ ∞ L (ball (0:Tip → ℝ) ρ)
  factor : ContDiffOn ℝ ∞ (additiveFactor m P) (ball (0:Tip → ℝ) ρ)
  scales : ContDiffOn ℝ ∞ (additiveScales m P) (ball (0:Tip → ℝ) ρ)
  hits : ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ i, additiveScales m P u i ∈ ball (1:ℝ) (1/2)
  volume : ∀ u ∈ ball (0:Tip → ℝ) ρ, (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure
    (I:=realModel) (M:=Resolved) (additiveMetric hm P u)) = m
  area : ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ b side, markedArea (additiveMetric hm P u) b side =
    markedArea (additiveMetric hm P 0) b side + P.a^2 * u b
  bound : ∀ u ∈ ball (0:Tip → ℝ) ρ, ‖L u‖ ≤ C * P.a^(ν+1)
  unique : ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ h v, AdditiveGaugeEquation m u h v ↔ v = L u h
  spatial : ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ h y, ContDiffOn ℝ ∞ (additiveShift m u (L u h) y)
    (ball (p y).center (δ/2))

set_option maxHeartbeats 4000000 in
theorem cut_response {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ ρ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < ρ ∧ 0 < C ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ (p : Resolved → SchauderPatch)
        (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ), CutResponse hm ρ C L := by
  obtain ⟨r,δ,ρ,_,_,_,_,C,_,_,_,hr,hd,le,hρ,_,pos,solve⟩ :=
    cut_additive_all_orders hm lo hi ha hb
  obtain ⟨t,σ,ht,hσ,graph⟩ := additive_graph (ν:=ν) (α:=α) hm hd le
  obtain ⟨b,τ,_,_,_,bp,hτ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨e,η,_,_,ep,hη,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨a,ap,small⟩ := Variational.eighth_radius_data
    (lt_min ht (lt_min bp (lt_min ep capScaleThreshold_pos)))
  let θ := min ρ (min σ (min τ η))
  have cp := (pos 0).1
  refine ⟨min r a,δ,θ,C 0,lt_min hr ap,hd,lt_min hρ (lt_min hσ (lt_min hτ hη)),cp,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,charts,_,_,correction⟩ := solve R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have aux := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  have red {x : ℝ} (l : min t (min b (min e capScaleThreshold)) ≤ x) : SmallScale P x :=
    ⟨aux.1.trans_le l,aux.2.1.trans_le l,aux.2.2.trans_le l⟩
  have shr : θ ≤ ρ := min_le_left _ _
  have shr' : θ ≤ min σ (min τ η) := min_le_right _ _
  have tiny := (min_le_right t (min b (min e capScaleThreshold))).trans (min_le_right _ _)
  have mid := shr'.trans (min_le_right _ _)
  have data := jet P (red ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨L,sm,sol⟩ := smooth_gauge_response_bound
    (mul_pos cp (Real.rpow_pos_of_pos P.ha (ν+1))).le
    (U:=ball (0:Tip → ℝ) θ)
    (G:=fun u h (w : WeightedC2 P p ν α δ) => AdditiveGaugeEquation m u h w)
    (fun u hu => graph (red (min_le_left _ _)) valid u
      (ball_subset_ball (shr'.trans (min_le_left _ _)) hu)) (by
        intro h hh
        obtain ⟨w,reg,_,spec⟩ := correction h hh
        refine ⟨w,reg.mono (ball_subset_ball shr),?_⟩
        intro u hu
        obtain ⟨_,_,eq,_,_,_,_,bound⟩ := spec u (ball_subset_ball shr hu)
        exact ⟨eq,by simpa only [norm_iteratedFDeriv_zero] using (bound 0).1⟩)
  obtain ⟨_,_,_,mass⟩ := correction 0 (by simp)
  refine ⟨P,pa,S,p,L,valid,hd,le,red (tiny.trans (min_le_right _ _)),charts.mono shr,sm,
    ?_,?_,?_,fun u hu => (mass u (ball_subset_ball shr hu)).1,
    fun u hu => (mass u (ball_subset_ball shr hu)).2.1,
    fun u hu => (sol u hu).1,fun u hu => (sol u hu).2,?_⟩
  · exact fun u hu => (data u (ball_subset_ball (mid.trans (min_le_left _ _)) hu)).2.1.1.contDiffWithinAt
  · exact fun u hu => (data u (ball_subset_ball (mid.trans (min_le_left _ _)) hu)).1.1.contDiffWithinAt
  · exact fun u hu => (inputs P (red (tiny.trans (min_le_left _ _))) u
      (ball_subset_ball (mid.trans (min_le_right _ _)) hu)).2.2.1
  · intro u hu
    apply response_shift_smooth hd
    intro i
    obtain ⟨w,_,_,spec⟩ := correction (Pi.single i 1) (by rw [Pi.norm_single,norm_one])
    obtain ⟨_,_,eq,_,_,smooth,_⟩ := spec u (ball_subset_ball shr hu)
    exact ⟨w,(eq _).mp (((sol u hu).2 _ _).mpr rfl),smooth⟩

end Ricci5.Kummer.RealGeometry
