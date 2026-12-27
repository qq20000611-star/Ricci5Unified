import Ricci5.KummerTipwiseCharts
import Ricci5.KummerTipwiseIso
import Ricci5.KummerAdditiveInputs
import Ricci5.KummerHomotheticEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transfer the isomorphism on the independent cap family to the
metric with prescribed total volume, in actual additive coordinates. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open scoped Manifold

def additiveCharts (m : ℝ) (P : BackgroundScale) (p : Resolved → SchauderPatch) (u : Tip → ℝ) :=
  scaledCharts (tipwisePath P p (additiveScales m P u)) (additiveFactor m P u)

def AdditiveChartLaw {m : ℝ} (hm : 0 < m) (P : BackgroundScale)
    (p : Resolved → SchauderPatch) (δ ρ : ℝ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    ∃ F : E → Resolved, (x = (p y).center → F x = y) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) realModel (⊤ : ℕ∞) F z ∧
        ∀ u ∈ ball (0 : Tip → ℝ) ρ, ∀ i j : Fin 4,
          (p y).scale P ^ 2 * additiveCharts m P p u y z i j =
            (additiveMetric hm P u).inner (F z)
              (mfderiv 𝓘(ℝ,E) realModel F z (ax i))
              (mfderiv 𝓘(ℝ,E) realModel F z (ax j))

theorem additive_chart_law {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    {p : Resolved → SchauderPatch} {δ ρ : ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (hits : ∀ u ∈ ball (0 : Tip → ℝ) ρ, ∀ b, additiveScales m P u b ∈ ball (1:ℝ) (1/2)) :
    AdditiveChartLaw hm P p δ ρ := by
  intro y x hx
  obtain ⟨F,center,chart⟩ := tipwise_chart_pullback sm valid hd le y x hx
  refine ⟨F,center,?_⟩
  filter_upwards [chart] with z hz
  refine ⟨hz.1,?_⟩
  intro u hu i j
  rw [additiveMetric,balancedMetric,markedNormalized_pair]
  exact hz.2 (additiveInput m P u) (hits u hu) (additiveFactor m P u) i j

theorem scaled_operator_pair {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ c a b M N : ℝ} {g : ChartMetrics}
    (U : TestSource P ν α ≃L[ℝ] WeightedC2 P p ν α δ)
    (pos : 0 < a) (lo : a ≤ c) (hi : c ≤ b)
    (hu : ‖U.toContinuousLinearMap‖ ≤ M) (hv : ‖U.symm.toContinuousLinearMap‖ ≤ N)
    (eq : ∀ f w, MetricEquation g w f ↔ w = U f) :
    ∃ (A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
      (T : TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ),
      ‖A‖ ≤ a⁻¹*N ∧ ‖T‖ ≤ b*M ∧
      (∀ f w, MetricEquation (scaledCharts g c) w f ↔ A w = f) ∧
      (∀ f w, A w = f ↔ w = T f) := by
  have hc := pos.trans_le lo
  have e (f : TestSource P ν α) (w : WeightedC2 P p ν α δ) :
      U.symm.toContinuousLinearMap w = f ↔ w = U.toContinuousLinearMap f :=
    U.symm_apply_eq
  have act := fun f w => (eq f w).trans (e f w).symm
  obtain ⟨p₁,p₂⟩ := metric_operators_scaled hc U.symm.toContinuousLinearMap
    U.toContinuousLinearMap act e
  refine ⟨_,_,?_,?_,p₁,p₂⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le pos lo) hv
      (norm_nonneg _) (inv_pos.mpr pos).le
  · rw [norm_smul,Real.norm_of_nonneg hc.le]
    exact mul_le_mul hi hu (norm_nonneg _) (hc.le.trans hi)

end Ricci5.Kummer.RealGeometry
