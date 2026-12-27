import Ricci5.KummerFiveManifold
import Ricci5.KummerPathK3
import Ricci5.FlowRegularity

/-! # Topological and quantifier details of the scalar curvature extension question -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace Ricci5

variable {X : Type} [TopologicalSpace X] [ChartedSpace Space5 X]

/-- Formulation on closed connected five-manifolds, with extension by a longer flow
agreeing on the entire original time interval. -/
def ScalarExtensionCriterion : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace Space5 M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℝ,Space5) ∞ M] (T : ℝ), 0 < T → ∀ g : ChartRicciFlow M T,
    (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B) →
    ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow M T',
      ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target

variable [IsManifold 𝓘(ℝ,Space5) ∞ X] [CompactSpace X] [ConnectedSpace X]

/-- The supremum in the endpoint theorem is attained on each time slice. -/
theorem ChartRicciFlow.peak_attained {T t : ℝ} (g : ChartRicciFlow X T)
    (k : t ∈ Ico 0 T) : ∃ p, g.riemannNorm t p = g.peak t :=
  (isCompact_range (g.continuous_riemannNorm_slice k)).sSup_mem (range_nonempty _)

/-- The all-late-times quantifier, without using a chosen subsequence. -/
theorem ChartRicciFlow.late_points {T : ℝ} (g : ChartRicciFlow X T)
    (p : 0 < T) (v : Tendsto g.peak (𝓝[<] T) atTop) (C : ℝ) :
    ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ ∃ x, C < g.riemannNorm t x := by
  filter_upwards [Ico_mem_nhdsLT p,v.eventually (eventually_gt_atTop C)] with t m k
  obtain ⟨x,e⟩ := g.peak_attained m
  exact ⟨m,x,e.symm ▸ k⟩

theorem FiniteMaximalBoundedScalarOn.refutes [T2Space X] [SecondCountableTopology X]
    (w : FiniteMaximalBoundedScalarOn X) : ¬ScalarExtensionCriterion := by
  obtain ⟨T,p,g,b,_,c⟩ := w
  intro h
  exact c (h X T p g b)

namespace Kummer

/-- Here the product has the real chart atlas of the fixed complex resolution and circle.
Its five-dimensional model has no boundary. -/
theorem geometry [FlatShape] :
    KummerK3 ∧ CompactSpace FiveManifold ∧ T2Space FiveManifold ∧
      SecondCountableTopology FiveManifold ∧ ConnectedSpace FiveManifold ∧
      IsManifold 𝓘(ℝ,Space5) ∞ FiveManifold :=
  ⟨kummer_k3,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

end Kummer
end Ricci5
