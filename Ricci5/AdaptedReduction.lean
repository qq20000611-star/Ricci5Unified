import Ricci5.AdaptedCap
import Ricci5.GluingReduction

/-! Conditional five-dimensional curvature conclusions with intrinsic and
ambient curvatures and the extrinsic error all derived in adapted charts. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Manifold ContDiff
namespace Ricci5

theorem curvature_conclusions_of_adapted_charts {X Y Z : Type*} [TopologicalSpace X]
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
    (cap : AdaptedCap g) :
    CurvatureConclusion g (M₀ + 12*(heatUpperConstant T M₀ (entropyAllowance T M₀ C)) ^
      (1/3 : ℝ)*(sliceBound ν K) ^ (1/3 : ℝ)*T ^ (1/6 : ℝ)) :=
  curvature_conclusions_of_gluing_estimates hT hC hK hm g μ ν kernel form rep calculus sob
    transport fibres initial slice_continuous (cap.gluedCap hT)

end Ricci5
