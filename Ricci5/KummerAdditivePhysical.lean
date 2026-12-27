import Ricci5.KummerAdditiveGauge
import Ricci5.KummerFrechetPhysical

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Back to physical scale. The unweighted chart estimate holds on
every smaller ball, with the same constant for every direction in
the unit ball and for all unit arguments of the multilinear jet. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open MeasureTheory DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem additive_chart_equation {m ν α δ : ℝ} {P : BackgroundScale}
    {p : Resolved → SchauderPatch} {w : WeightedC2 P p ν α δ} {u h : Tip → ℝ}
    (eq : AdditiveGaugeEquation m u h w)
    {y : Resolved} (valid : (p y).valid P y δ) {x : E} (hx : x ∈ ball (p y).center δ) :
    roughOne (additiveCharts m P p u y) (chartGauge w y) x =
      bianchi (additiveCharts m P p u y)
        (tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y) x := by
  rw [chartGauge,Physical.rough_smul,eq y x hx,TipBianchiRow,smul_smul,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos valid.scale_pos _).ne',one_smul]
  rfl

set_option maxHeartbeats 2800000 in
theorem cut_additive_physical {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (C D : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ (∀ n, 0 < C n ∧ 0 < D n) ∧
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
          (∀ y, ∀ x ∈ ball (p y).center δ,
            roughOne (additiveCharts m P p u y) (chartGauge (w u) y) x =
              bianchi (additiveCharts m P p u y)
                (tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y) x) ∧
          ∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1) ∧
            ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y s, s < δ →
              OnBall (fun x => iteratedFDeriv ℝ n
                (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u d)
                (p y).center s α (D n * P.a^(ν+1) / (radiusAt P.a y)^ν) := by
  obtain ⟨r,δ,ρ,_,_,_,C,hr,hd,le,hρ,pos,solve⟩ := cut_additive_gauge hm lo hi ha hb
  obtain ⟨K,hk,est⟩ := frechet_physical_bound (α:=α) lo hd
  refine ⟨min r 1,δ,ρ,C,fun n => K*C n,lt_min hr one_pos,hd,le,hρ,
    fun n => ⟨(pos n).2.2.2,mul_pos hk (pos n).2.2.2⟩,?_⟩
  intro R hit
  obtain ⟨P,a,S,p,valid,charts,_,_,_,_,spec,correction⟩ :=
    solve R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have small : P.a ≤ 1 := by
    rw [a]
    exact pow_le_one₀ hit.1.le (hit.2.le.trans (min_le_right _ _))
  refine ⟨P,a,S,p,valid,charts,?_⟩
  intro h hh
  obtain ⟨_,w,_,smooth,get⟩ := correction h hh
  refine ⟨w,smooth,?_⟩
  intro u hu
  obtain ⟨_,_,eq,bound⟩ := get u hu
  have law := (eq (w u)).mpr rfl
  exact ⟨(spec u hu).1,(spec u hu).2.1,eq,fun y _ hx => additive_chart_equation law (valid y) hx,
    fun n => ⟨(bound n).2,est small valid isOpen_ball smooth n hu (bound n).2⟩⟩

end Ricci5.Kummer.RealGeometry
