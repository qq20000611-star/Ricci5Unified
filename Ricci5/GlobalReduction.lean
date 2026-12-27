import Ricci5.FlowRegularity
import Ricci5.AdaptedReduction

/-! The final implication for the given metric, including maximality.
Spatial and spacetime curvature continuity are proved from the input atlas. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Manifold ContDiff
namespace Ricci5

/-- The four analytic inputs to the heat representation for an actual flow. -/
structure HeatEvolutionIdentities {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X]
    [MeasurableSpace X] {T : ℝ} (g : ChartRicciFlow X T) (μ : ℝ → Measure X)
    (K : ℝ → ℝ → X → X → ℝ) : Prop where
  kernel_integrable : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x, Integrable (K s t x) (μ s)
  mass_one : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x, ∫ y, K s t x y ∂(μ s) = 1
  time_integrable : ∀ {t}, 0 < t → t < T → ∀ x,
    IntervalIntegrable (fun s => ∫ y, K s t x y * (g.ricciNorm s y)^2 ∂(μ s)) volume 0 t
  duhamel : ∀ {t}, 0 < t → t < T → ∀ x, g.scalar t x =
    (∫ y, K 0 t x y * g.scalar 0 y ∂(μ 0)) +
    2 * ∫ s in (0:ℝ)..t, ∫ y, K s t x y * (g.ricciNorm s y)^2 ∂(μ s)

/-- The local cap already obstructs a longer smooth flow. The marked
points can move arbitrarily, and no heat representation is needed. -/
theorem AdaptedCap.no_metric_extension {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [CompactSpace X] {T : ℝ} {g : ChartRicciFlow X T}
    (cap : AdaptedCap g) (hT : 0 < T) :
    ¬ ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow X T',
      ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target := by
  rintro ⟨T',h,e,hmetric⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).bddAbove_image
    (e.continuousOn_riemannNorm_slab h)
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  obtain ⟨t,ht,hgt⟩ := (htime.and ((cap.marked_norm_blowup hT).eventually_gt_atTop B)).exists
  let p := cap.point t
  have he : e.riemannNorm t p = g.riemannNorm t p := LocalMetric.riemannNorm_congr
    (chartAt Space5 p).open_target (hmetric t ht p) (mem_chart_target Space5 p)
  exact hgt.not_ge (he ▸ (hB ⟨(t,p), ⟨⟨ht.1,ht.2.le⟩, mem_univ p⟩, rfl⟩ : e.riemannNorm t p ≤ B))

/-- Spatial measurability of the initial scalar curvature and the Ricci
source is automatic on the Borel manifold, for every slice measure. -/
theorem ChartRicciFlow.heatEvolutionData {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : ℝ}
    (g : ChartRicciFlow X T) (hT : 0 < T) {μ : ℝ → Measure X} {kernel : ℝ → ℝ → X → X → ℝ}
    (rep : HeatEvolutionIdentities g μ kernel) :
    HeatEvolutionData T μ g.scalar g.ricciNorm kernel :=
  { rep with
    initial_measurable := (g.continuous_scalar_slice ⟨le_rfl,hT⟩).aestronglyMeasurable
    ricci_measurable := fun _ ht => (g.continuous_ricciNorm_slice ht).aestronglyMeasurable }

theorem finite_maximal_of_adapted_charts {X Y Z : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {T C K M₀ : ℝ} {m : ℕ}
    (hT : 0 < T) (hC : 0 < C) (hK : 0 < K) (hm : 15 ≤ m) (g : ChartRicciFlow X T)
    (μ : ℝ → Measure X) (ν : Measure Z) [IsFiniteMeasure ν] (kernel : ℝ → ℝ → X → X → ℝ)
    (form : HeatForm X) (rep : HeatEvolutionIdentities g μ kernel)
    (calculus : HeatKernelCalculus T μ g.scalar kernel form) (sob : InitialSobolev C (μ 0) form)
    (transport : PerelmanTransport T μ g.scalar form)
    (fibres : ∀ t ∈ Ico 0 T, GluedFibreSlice Y Z (μ t) ν (g.ricciNorm t) K m)
    (initial : ∀ x, |g.scalar 0 x| ≤ M₀) (cap : AdaptedCap g) :
    CurvatureConclusion g (M₀ + 12*(heatUpperConstant T M₀ (entropyAllowance T M₀ C)) ^
      (1/3 : ℝ)*(sliceBound ν K) ^ (1/3 : ℝ)*T ^ (1/6 : ℝ)) ∧ FiniteMaximalBoundedScalarOn X := by
  have hc := curvature_conclusions_of_adapted_charts hT hC hK hm g μ ν kernel form (g.heatEvolutionData hT rep) calculus sob
    transport fibres initial (fun _ ht => g.continuous_riemannNorm_slice ht) cap
  exact ⟨hc, hc.finite_maximal hT⟩

end Ricci5
