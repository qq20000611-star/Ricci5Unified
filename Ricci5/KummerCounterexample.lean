import Ricci5.KummerCoveringBound
import Ricci5.KummerFinalPrepared
import Ricci5.KummerFinalMeaning

/-! # A finite-time singular Ricci flow with bounded scalar curvature on Kummer K3 × S¹

The lattice shape can be chosen freely. The final statements also use one explicit
choice, so they quantify over no analytic inputs and require no global instances.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace Ricci5

namespace Kummer

/-- The constructed branch gives a smooth positive solution on the given manifold.
The scalar estimate and the curvature divergence hold for the very same solution. -/
theorem finite_maximal_bounded_scalar [FlatShape] :
    FiniteMaximalBoundedScalarOn FiveManifold := by
  obtain ⟨L,p⟩ := Final.prepared
  obtain ⟨l,⟨s₀,j,e,c⟩,b⟩ := (p.and (Covering.bounded L)).exists
  exact Final.flow s₀ (b s₀ j 1 one_pos e) c

/-- Includes the topology, the K3 structure, and the original smooth atlas. -/
theorem counterexample [FlatShape] :
    KummerK3 ∧ CompactSpace FiveManifold ∧ T2Space FiveManifold ∧
      SecondCountableTopology FiveManifold ∧ ConnectedSpace FiveManifold ∧
      IsManifold 𝓘(ℝ,Space5) ∞ FiveManifold ∧ FiniteMaximalBoundedScalarOn FiveManifold := by
  obtain ⟨k,c,d,s,u,r⟩ := geometry
  exact ⟨k,c,d,s,u,r,finite_maximal_bounded_scalar⟩

/-- A concrete carrier and flow, with no parameters left to choose. -/
theorem square_counterexample :
    letI : FlatShape := squareShape
    KummerK3 ∧ FiniteMaximalBoundedScalarOn (Resolved × Circle) := by
  let _ : FlatShape := squareShape
  exact ⟨kummer_k3,finite_maximal_bounded_scalar⟩

end Kummer

/-- Quantified over closed connected smooth manifolds of real dimension five. -/
theorem closed_five_counterexample :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace Space5 M),
      CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
      IsManifold 𝓘(ℝ,Space5) ∞ M ∧ FiniteMaximalBoundedScalarOn M := by
  let _ : Kummer.FlatShape := Kummer.squareShape
  exact ⟨Kummer.FiveManifold,inferInstance,inferInstance,Kummer.counterexample.2⟩

/-- A uniform bound on scalar curvature does not imply smooth extension in dimension five. -/
theorem scalar_extension_criterion_false : ¬ScalarExtensionCriterion := by
  let _ : Kummer.FlatShape := Kummer.squareShape
  exact Kummer.finite_maximal_bounded_scalar.refutes

end Ricci5
