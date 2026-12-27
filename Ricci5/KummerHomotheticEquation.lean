import Ricci5.KummerMetricSolver
import Ricci5.KummerPatchHomothety

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A constant homothety on every normalized chart multiplies the rough
operator by the inverse factor. The solution operator acquires the
original factor, with no change of the weighted input or output spaces. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder.SecondOrder.Change

def scaledCharts (m : ChartMetrics) (c : ℝ) : ChartMetrics := fun y x => c • m y x

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

theorem metric_equation_scaled (m : ChartMetrics) {c : ℝ} (hc : 0 < c)
    (w : WeightedC2 P p ν α δ) (f : TestSource P ν α) :
    MetricEquation (scaledCharts m c) w f ↔ MetricEquation m w (c • f) := by
  unfold scaledCharts
  simp only [MetricEquation, rough_smul_metric _ _ _ hc,
    inv_smul_eq_iff₀ hc.ne', map_smul, SchauderPatch.read_smul]

theorem metric_operators_scaled {m : ChartMetrics} {c : ℝ} (hc : 0 < c)
    (A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
    (T : TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
    (act : ∀ f w, MetricEquation m w f ↔ A w = f)
    (inv : ∀ f w, A w = f ↔ w = T f) :
    (∀ f w, MetricEquation (scaledCharts m c) w f ↔ (c⁻¹ • A) w = f) ∧
    (∀ f w, (c⁻¹ • A) w = f ↔ w = (c • T) f) := by
  constructor
  · intro f w
    rw [metric_equation_scaled m hc, act, smul_apply,
      inv_smul_eq_iff₀ hc.ne']
  · intro f w
    rw [smul_apply, inv_smul_eq_iff₀ hc.ne', inv, map_smul,
      smul_apply]

end Ricci5.Kummer.RealGeometry
