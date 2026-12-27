import Ricci5.CurvatureJets
import Ricci5.EguchiHanson
import Ricci5.EntropyReduction
import Ricci5.MetricScaling
import Ricci5.CapScales

/-! From the actual four-dimensional metric jets on a shrinking fibre to a
quantitative curvature gap and the curvature conclusion for the ambient flow. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Manifold ContDiff
namespace Ricci5

/-- Coordinates here are already the chosen rescaling charts. The factor
on the metric is taken in the convergence hypothesis, not on its curvature.
The two-plane is identified with the radial coordinate plane in these charts. -/
structure EguchiHansonCap {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) extends CapPlaneValues T q where
  estimates : CapScaleEstimates (𝓝[<] T) scale ii11 ii22 ii12
  fibre_metric : ℝ → EguchiHanson.Space4 → EguchiHanson.Mat4
  chart_point : ℝ → EguchiHanson.Space4
  intrinsic_plane : ∀ᶠ t in 𝓝[<] T,
    intrinsic t = LocalMetric.coordinateSectional (fibre_metric t) (chart_point t) 0 1
  convergence : MetricTwoJetLimit (𝓝[<] T) chart_point (EguchiHanson.samplePoint 1)
    (fun t y => ((scale t)^2)⁻¹ • fibre_metric t y) (EguchiHanson.metric 1)

theorem EguchiHansonCap.rescaled_sectional_limit {X : Type*} {T : ℝ} {q : ℝ → X → ℝ}
    (cap : EguchiHansonCap T q) :
    Tendsto (fun t => cap.scale t^2*cap.intrinsic t) (𝓝[<] T) (𝓝 (-(1/32) : ℝ)) := by
  have hs := EguchiHanson.sample_mem (a := 1) (by norm_num)
  have hg := EguchiHanson.metric_posDef (by norm_num : (0:ℝ)<1) hs
  have hp := EguchiHanson.radial_gram_pos (by norm_num : (0:ℝ)<1) hs
  have hlim := cap.convergence.sectional hg.det_pos.ne' 0 1 hp.ne'
  rw [EguchiHanson.unit_radial_sectional] at hlim
  apply hlim.congr'
  filter_upwards [cap.estimates.scale_pos, cap.intrinsic_plane] with t ha he
  rw [he, LocalMetric.sectional_scale (cap.fibre_metric t) (inv_ne_zero (pow_ne_zero _ ha.ne')),
    div_inv_eq_mul, mul_comm]

theorem EguchiHansonCap.intrinsic_gap {X : Type*} {T : ℝ} {q : ℝ → X → ℝ}
    (cap : EguchiHansonCap T q) :
    ∀ᶠ t in 𝓝[<] T, (1/64:ℝ) ≤ |cap.scale t^2*cap.intrinsic t| := by
  have h := cap.rescaled_sectional_limit.abs
  rw [show |(-(1/32) : ℝ)| = (1/32:ℝ) by norm_num] at h
  exact (h.eventually_const_lt (by norm_num : (1/64:ℝ)<1/32)).mono fun _ ht => ht.le

def EguchiHansonCap.shrinkingCap {X : Type*} {T : ℝ} {q : ℝ → X → ℝ}
    (cap : EguchiHansonCap T q) : ShrinkingCapData T q where
  toCapPlaneValues := cap.toCapPlaneValues
  scale_zero := cap.estimates.radius_zero
  scale_pos := cap.estimates.scale_pos
  ii11_small := cap.estimates.normal_component_zero _ (cap.estimates.normal_bound.mono fun _ h => h.1)
  ii22_small := cap.estimates.normal_component_zero _ (cap.estimates.normal_bound.mono fun _ h => h.2.1)
  ii12_small := cap.estimates.normal_component_zero _ (cap.estimates.normal_bound.mono fun _ h => h.2.2)
  gap := 1/64
  gap_pos := by norm_num
  intrinsic_gap := cap.intrinsic_gap

/-- Both the heat-kernel upper bound and the cap curvature gap are derived.
Existence of the underlying Kummer gluing is still a mathematical input. -/
theorem curvature_conclusions_of_model_convergence {X Y Z : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {T C K M₀ : ℝ} {m : ℕ}
    (hT : 0 < T) (hC : 0 < C) (hK : 0 < K) (hm : 15 ≤ m) (g : ChartRicciFlow X T)
    (μ : ℝ → Measure X) (ν : Measure Z) [IsFiniteMeasure ν] (kernel : ℝ → ℝ → X → X → ℝ)
    (form : HeatForm X) (rep : HeatRepresentation T μ g.scalar g.ricciNorm kernel)
    (calculus : HeatKernelCalculus T μ g.scalar kernel form) (sob : InitialSobolev C (μ 0) form)
    (transport : PerelmanTransport T μ g.scalar form)
    (fibres : ∀ t ∈ Ico 0 T, FibreSlice Y Z (μ t) ν (g.ricciNorm t) K m)
    (initial : ∀ x, |g.scalar 0 x| ≤ M₀)
    (slice_continuous : ∀ t ∈ Ico 0 T, Continuous (g.riemannNorm t))
    (cap : EguchiHansonCap T g.riemannNorm) :
    CurvatureConclusion g (M₀ + 12*(heatUpperConstant T M₀ (entropyAllowance T M₀ C)) ^
      (1/3 : ℝ)*(sliceBound ν K) ^ (1/3 : ℝ)*T ^ (1/6 : ℝ)) :=
  curvature_conclusions_of_initial_sobolev hT hC hK hm g μ ν kernel form rep calculus sob
    transport fibres initial slice_continuous cap.shrinkingCap

end Ricci5
