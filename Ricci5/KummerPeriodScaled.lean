import Ricci5.KummerNormalizedGauge
import Ricci5.KummerPeriodFactor
import Ricci5.KummerScalarProductBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passing to the marked density normalization preserves uniqueness
of the true covector equation. The change of size cancels when the
solution is raised by the metric. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

def normalizedPeriod (P : BackgroundScale) (p : Resolved → SchauderPatch) (u : ℝ) :=
  scaledCharts (areaPath P p (areaCoordinate u)) (periodFactor P u)

theorem period_unique_scaled {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ u : ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    (dc : DifferentiableAt ℝ (periodFactor P) u) {w : WeightedC2 P p ν α δ}
    (eq : ∀ v : WeightedC2 P p ν α δ, PeriodGaugeEquation u v ↔ v = w)
    (v : WeightedC2 P p ν α δ) :
    NormalizedGaugeEquation (periodFactor P) u v ↔ v = periodFactor P u • w := by
  have hc := periodFactor_pos P u
  have iff := (normalized_gauge_iff sm valid le hit diff hc dc
    ((periodFactor P u)⁻¹ • v)).trans (eq _)
  rw [smul_inv_smul₀ hc.ne',inv_smul_eq_iff₀ hc.ne'] at iff
  exact iff

def adjustedCost (D M : ℕ → ℝ) (n : ℕ) := |scalarProductCost D M n| + 1

theorem adjustedCost_pos (D M : ℕ → ℝ) (n : ℕ) : 0 < adjustedCost D M n :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos

theorem factor_action_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set ℝ} {a : ℝ → ℝ} {f : ℝ → X} {D M : ℕ → ℝ}
    (hu : IsOpen U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (ba : ∀ n b, b ∈ U → ‖iteratedDeriv n a b‖ ≤ D n)
    (bf : ∀ n b, b ∈ U → ‖iteratedDeriv n f b‖ ≤ M n)
    (n : ℕ) (b : ℝ) (hb : b ∈ U) :
    ‖iteratedDeriv n (fun t => a t • f t) b‖ ≤ adjustedCost D M n := by
  have h := scalar_product_bound (C:=M) (ε:=1) hu ha hf ba
    (fun k t ht => (bf k t ht).trans_eq (mul_one _).symm) n b hb
  rw [mul_one] at h
  exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Ricci5.Kummer.RealGeometry
