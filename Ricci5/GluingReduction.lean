import Ricci5.GluedCap
import Ricci5.GluedFibres

/-! The local metric and annular Ricci estimates give the central two-jet
limit, the shell inequalities and the global sixth moment. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Manifold ContDiff
namespace Ricci5

/-- Conditional curvature theorem for a smooth flow with weighted gluing
estimates, chart volume identities and heat evolution data. -/
theorem curvature_conclusions_of_gluing_estimates {X Y Z : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {T C K M₀ : ℝ} {m : ℕ}
    (hT : 0 < T) (hC : 0 < C) (hK : 0 < K) (hm : 15 ≤ m) (g : ChartRicciFlow X T)
    (μ : ℝ → Measure X) (ν : Measure Z) [IsFiniteMeasure ν] (kernel : ℝ → ℝ → X → X → ℝ)
    (form : HeatForm X) (rep : HeatEvolutionData T μ g.scalar g.ricciNorm kernel)
    (calculus : HeatKernelCalculus T μ g.scalar kernel form) (sob : InitialSobolev C (μ 0) form)
    (transport : PerelmanTransport T μ g.scalar form)
    (fibres : ∀ t ∈ Ico 0 T, GluedFibreSlice Y Z (μ t) ν (g.ricciNorm t) K m)
    (initial : ∀ x, |g.scalar 0 x| ≤ M₀)
    (slice_continuous : ∀ t ∈ Ico 0 T, Continuous (g.riemannNorm t))
    (cap : GluedCap T g.riemannNorm) :
    CurvatureConclusion g (M₀ + 12*(heatUpperConstant T M₀ (entropyAllowance T M₀ C)) ^
      (1/3 : ℝ)*(sliceBound ν K) ^ (1/3 : ℝ)*T ^ (1/6 : ℝ)) := by
  let heat : HeatRepresentation T μ g.scalar g.ricciNorm kernel :=
    { rep with sixth_integrable := fun t ht =>
        ((fibres t ht).ambient_moment hK hm (rep.ricci_measurable t ht)).1 }
  exact curvature_conclusions_of_model_convergence hT hC hK hm g μ ν kernel form heat calculus sob
    transport (fun t ht => (fibres t ht).direct hK hm (rep.ricci_measurable t ht)) initial slice_continuous cap.modelCap

end Ricci5
