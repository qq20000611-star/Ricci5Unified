import Ricci5.CompactConvexCorrection
import DifferentialGeometry.Topology.FixedPoint.Brouwer

/-! A compact-convex fixed point in the topology of pointwise jets.
The bounds and identities defining the admissible jet arrays can vary
with the evaluation point and the derivative being evaluated. -/
noncomputable section
open Set
namespace Ricci5.Coupling

theorem compact_convex_fixed {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    {K : Set E} (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (F : K → K) (cf : Continuous F) : ∃ x : K, F x=x :=
  compact_convex_from_ball kc cv ne F cf (fun _ f hf =>
    DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous f hf)

theorem bounded_jet_fixed {ι : Type*} (M : ι → ℝ) {K : Set (ι → ℝ)}
    (closed : IsClosed K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (bound : ∀ x∈K, ∀ i, |x i|≤M i) (F : K → K)
    (continuous_components : ∀ i, Continuous (fun x : K => (F x).val i)) :
    ∃ x : K, F x=x := by
  have compactBox : IsCompact (univ.pi (fun i => Icc (-(M i)) (M i))) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have kc : IsCompact K := compactBox.of_isClosed_subset closed (fun x hx i _ => abs_le.mp (bound x hx i))
  exact compact_convex_fixed kc cv ne F (continuous_induced_rng.mpr (continuous_pi continuous_components))

end Ricci5.Coupling
