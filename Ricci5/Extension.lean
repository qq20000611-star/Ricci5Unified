import Ricci5.Reduction
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Curvature can be compared on a chart without assuming that extensions of
its coefficient functions agree outside the chart. -/

noncomputable section
open Set Filter Topology
namespace Ricci5
namespace LocalMetric

private theorem partialDeriv_congr {f h : Space5 → ℝ} {x : Space5} (i : Index5)
    (he : f =ᶠ[𝓝 x] h) : partialDeriv f i x = partialDeriv h i x :=
  congrArg (fun A : Space5 →L[ℝ] ℝ => A (Pi.single i 1)) he.fderiv_eq

private theorem christoffel_congr {U : Set Space5} (hU : IsOpen U)
    {g h : Space5 → MetricMatrix} (he : EqOn g h U) (l k j : Index5) :
    EqOn (fun y => christoffel g y l k j) (fun y => christoffel h y l k j) U := by
  intro x hx
  have hc (i m : Index5) : (fun y => g y i m) =ᶠ[𝓝 x] (fun y => h y i m) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun _ hy =>
      congrArg (fun A : MetricMatrix => A i m) (he hy)
  simp only [christoffel, he hx, partialDeriv_congr _ (hc _ _)]

private theorem riemann_congr {U : Set Space5} (hU : IsOpen U)
    {g h : Space5 → MetricMatrix} (he : EqOn g h U) (l k i j : Index5) :
    EqOn (fun y => riemann g y l k i j) (fun y => riemann h y l k i j) U := by
  intro x hx
  have hΓ (a b c : Index5) : christoffel g x a b c = christoffel h x a b c :=
    christoffel_congr hU he a b c hx
  have hc (a b c : Index5) :
      (fun y => christoffel g y a b c) =ᶠ[𝓝 x] (fun y => christoffel h y a b c) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun _ hy => christoffel_congr hU he a b c hy
  simp only [riemann, hΓ, partialDeriv_congr _ (hc _ _ _)]

theorem riemannNorm_congr {U : Set Space5} (hU : IsOpen U)
    {g h : Space5 → MetricMatrix} (he : EqOn g h U) :
    EqOn (riemannNorm g) (riemannNorm h) U := by
  intro x hx
  have hR (l k i j : Index5) : riemann g x l k i j = riemann h x l k i j :=
    riemann_congr hU he l k i j hx
  simp only [riemannNorm, he hx, hR]

end LocalMetric

/-- On any candidate extended flow whose curvature norm is continuous on the
closed slab, agreement of the old and new *metrics* already gives a contradiction. -/
theorem no_metric_extension_with_continuous_curvature {X : Type*}
    [TopologicalSpace X] [ChartedSpace Space5 X] {T B : ℝ} {g : ChartRicciFlow X T}
    (hc : CurvatureConclusion g B) :
    ¬ ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow X T',
      (∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target) ∧
      ContinuousOn (fun u : ℝ × X => e.riemannNorm u.1 u.2) (Icc 0 T ×ˢ univ) := by
  rintro ⟨_, _, e, hmetric, hcont⟩
  apply hc.no_curvature_extension
  refine ⟨_, hcont, ?_⟩
  intro t ht x
  exact LocalMetric.riemannNorm_congr (chartAt Space5 x).open_target (hmetric t ht x)
    (mem_chart_target Space5 x)

/-- The existence statement on a specified five-dimensional manifold. To recover
the manuscript's topology one must instantiate X by the resolved Kummer K3
times a circle. Extension means equality of the old metrics on chart targets. -/
def FiniteMaximalBoundedScalarOn (X : Type*) [TopologicalSpace X] [ChartedSpace Space5 X] : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ g : ChartRicciFlow X T,
    (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B) ∧
    Tendsto g.peak (𝓝[<] T) atTop ∧
    ¬ ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow X T',
      ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target

/-- A modular implication using a closed-slab regularity lemma for the
longer-time metric. FlowRegularity derives this lemma from the smooth atlas. -/
theorem finite_maximal_of_curvature_conclusion {X : Type*}
    [TopologicalSpace X] [ChartedSpace Space5 X] {T B : ℝ} {g : ChartRicciFlow X T}
    (hT : 0 < T) (hc : CurvatureConclusion g B)
    (regular : ∀ T' : ℝ, T < T' → ∀ e : ChartRicciFlow X T',
      ContinuousOn (fun u : ℝ × X => e.riemannNorm u.1 u.2) (Icc 0 T ×ˢ univ)) :
    FiniteMaximalBoundedScalarOn X := by
  refine ⟨T, hT, g, ⟨B, hc.scalar_bound⟩, hc.peak_blowup, ?_⟩
  rintro ⟨T', hT', e, hmetrics⟩
  exact no_metric_extension_with_continuous_curvature hc ⟨T', hT', e, hmetrics, regular T' hT' e⟩

end Ricci5
