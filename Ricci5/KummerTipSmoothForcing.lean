import Ricci5.KummerTipBianchiRate
import Ricci5.KummerTipSourceRead
import Ricci5.KummerTipSourceSmooth
import Ricci5.KummerTipMixture

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The genuine Bianchi source of a directional metric variation on
a family with a common homothety and separate tip scales. The area
map can couple the tips. The homothety is differentiated as well. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


def TipBianchiRow (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν : ℝ)
    (c : (Tip → ℝ) → ℝ) (s : (Tip → ℝ) → Tip → ℝ)
    (u h : Tip → ℝ) (y : Resolved) (x : E) : E :=
  (p y).scale P ^ (ν+1) • bianchi (scaledCharts (tipwisePath P p (s u)) (c u) y)
    (tipMetricRate P p c s u h y) x

set_option maxHeartbeats 2900000 in
theorem tip_smooth_forcing {ν α δ : ℝ} (lo : 0 < ν) (hi : ν < 2) (hd : 0 < δ)
    (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) (D : ℕ → ℝ) :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < C n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ (c : (Tip → ℝ) → ℝ) (s : (Tip → ℝ) → Tip → ℝ) (h : Tip → ℝ), ‖h‖ ≤ 1 →
      ∃ f : (Tip → ℝ) → TestSource P ν α,
        ∀ u, (∀ t, s u t ∈ ball (1:ℝ) (1/2)) → 0 < c u → DifferentiableAt ℝ c u →
        ContDiffAt ℝ (⊤ : ℕ∞) s u → (∀ n, ‖iteratedFDeriv ℝ n s u‖ ≤ D n) →
        ContDiffAt ℝ (⊤ : ℕ∞) f u ∧
        (∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ C n * P.a^(ν+1)) ∧
        ∀ y, ∀ x ∈ ball (p y).center δ,
          (p y).read P (ν+2) (TestSource.toForm (f u)) x = TipBianchiRow P p ν c s u h y x := by
  obtain ⟨r,C,hr,_,get⟩ := tip_source_smooth lo hi hd le ha hb
  refine ⟨min r capScaleThreshold,fun n => |tipSourceCost D C n|+1,
    lt_min hr capScaleThreshold_pos,fun n => by positivity,?_⟩
  intro P p small valid c s h hh
  have red {e : ℝ} (he : min r capScaleThreshold ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le he,small.2.1.trans_le he,small.2.2.trans_le he⟩
  choose F sm spec using get (red (min_le_left _ _)) valid
  refine ⟨tipMixture F s h,?_⟩
  intro u hits hc dc ds bd
  have nn := Real.rpow_nonneg P.ha.le (ν+1)
  obtain ⟨smooth,est⟩ := tip_mixture_bound (C:=C) nn hh sm
    (fun t n b hit => (spec t n b hit).1) ds bd hits
  refine ⟨smooth,fun n => (est n).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) nn),?_⟩
  intro y x hx
  rw [TipBianchiRow,tip_bianchi_rate (red (min_le_right _ _)) valid le hits hc dc
    (ds.differentiableAt (by simp)) h y x hx]
  apply tip_source_read (F:=F) _ hits _ y x hx
  intro t b hit
  simpa only [iteratedDeriv_zero] using (spec t 0 b hit).2

end Ricci5.Kummer.RealGeometry
