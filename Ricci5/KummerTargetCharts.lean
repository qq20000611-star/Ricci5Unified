import Ricci5.KummerHomotheticCharts
import Ricci5.KummerTargetFactor
import Ricci5.KummerPeriodScaled

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Fixed local maps for the prescribed volume metric. The input u
is the increment in the unnormalized exceptional area divided by a². -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open scoped Manifold

def targetCharts (m : ℝ) (P : BackgroundScale) (p : Resolved → SchauderPatch) (u : ℝ) :=
  scaledCharts (areaPath P p (areaCoordinate u)) (targetFactor m P u)

def FixedMetricCharts {m : ℝ} (hm : 0 < m) (P : BackgroundScale)
    (p : Resolved → SchauderPatch) (δ ρ : ℝ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    ∃ F : E → Resolved, (x = (p y).center → F x = y) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) realModel (⊤ : ℕ∞) F z ∧
        ∀ u ∈ ball (0:ℝ) ρ, ∀ i j : Fin 4,
          (p y).scale P ^ 2 * targetCharts m P p u y z i j =
            (prescribedMetric hm P u).inner (F z)
              (mfderiv 𝓘(ℝ,E) realModel F z (ax i))
              (mfderiv 𝓘(ℝ,E) realModel F z (ax j))

theorem target_charts_fixed {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    {p : Resolved → SchauderPatch} {δ ρ : ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (maps : MapsTo areaCoordinate (ball (0:ℝ) ρ) (ball (1:ℝ) (1/2))) :
    FixedMetricCharts hm P p δ ρ := by
  intro y x hx
  obtain ⟨F,center,h⟩ := period_chart_pullback sm valid le y x hx
  refine ⟨F,center,?_⟩
  filter_upwards [h] with z hz
  exact ⟨hz.1,fun u hu => hz.2 u (maps hu) _ (targetFactor_pos hm P u)⟩

theorem unique_target_gauge {m : ℝ} (hm : 0 < m)
    {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ u : ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    (dc : DifferentiableAt ℝ (targetFactor m P) u) {w : WeightedC2 P p ν α δ}
    (eq : ∀ v : WeightedC2 P p ν α δ, PeriodGaugeEquation u v ↔ v = w)
    (v : WeightedC2 P p ν α δ) :
    NormalizedGaugeEquation (targetFactor m P) u v ↔ v = targetFactor m P u • w := by
  have hc := targetFactor_pos hm P u
  have iff := (normalized_gauge_iff sm valid le hit diff hc dc
    ((targetFactor m P u)⁻¹ • v)).trans (eq _)
  rw [smul_inv_smul₀ hc.ne',inv_smul_eq_iff₀ hc.ne'] at iff
  exact iff

end Ricci5.Kummer.RealGeometry
