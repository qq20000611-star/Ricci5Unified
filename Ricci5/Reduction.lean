import Ricci5.Coordinates
import Ricci5.Fibres
import Ricci5.Gauss
import Ricci5.Scalar

/-! Conditional deduction for one and the same five-dimensional metric. The
existence of a Kummer Ricci flow with these geometric inputs is still open in
this formalization. All terminal limits are along t → T from the left. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace Ricci5

/-- Values along a possibly time-dependent point and a fibre two-plane.
The comparison with the ambient norm is imposed pointwise at that point. -/
structure CapPlaneValues {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) where
  point : ℝ → X
  scale : ℝ → ℝ
  intrinsic : ℝ → ℝ
  ambient : ℝ → ℝ
  ii11 : ℝ → ℝ
  ii22 : ℝ → ℝ
  ii12 : ℝ → ℝ
  gauss : ∀ᶠ t in 𝓝[<] T, intrinsic t = ambient t + ii11 t * ii22 t - ii12 t ^ 2
  sectional_bound : ∀ᶠ t in 𝓝[<] T, |ambient t| ≤ q t (point t)

/-- Limit version of the axial scale and second fundamental form estimates. -/
structure CapPlaneData {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) extends CapPlaneValues T q where
  scale_zero : Tendsto scale (𝓝[<] T) (𝓝 0)
  scale_pos : ∀ᶠ t in 𝓝[<] T, 0 < scale t
  ii11_small : Tendsto (fun t => scale t * ii11 t) (𝓝[<] T) (𝓝 0)
  ii22_small : Tendsto (fun t => scale t * ii22 t) (𝓝[<] T) (𝓝 0)
  ii12_small : Tendsto (fun t => scale t * ii12 t) (𝓝[<] T) (𝓝 0)

/-- The coarse input, requesting a uniform rescaled curvature gap directly. -/
structure ShrinkingCapData {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) extends CapPlaneData T q where
  gap : ℝ
  gap_pos : 0 < gap
  intrinsic_gap : ∀ᶠ t in 𝓝[<] T, gap ≤ |scale t ^ 2 * intrinsic t|

/-- The curvature conclusion on a given flow. The last clause is an obstruction
to a continuous extension of its actual curvature norm on the compact slab. -/
structure CurvatureConclusion {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X]
    {T : ℝ} (g : ChartRicciFlow X T) (B : ℝ) : Prop where
  scalar_bound : ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B
  peak_blowup : Tendsto g.peak (𝓝[<] T) atTop
  no_curvature_extension : ¬ ∃ F : ℝ × X → ℝ, ContinuousOn F (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Ico 0 T, ∀ x, F (t,x) = g.riemannNorm t x

/-- From pointwise fibre estimates, the ordinary forward heat kernel, and one
shrinking cap to both conclusions. No uniform sixth-moment or blow-up result
is supplied as an input. -/
theorem curvature_conclusions_of_inputs {X Y Z : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {T C K M₀ : ℝ} {m : ℕ}
    (hT : 0 < T) (hC : 0 ≤ C) (hK : 0 < K) (hm : 15 ≤ m) (g : ChartRicciFlow X T)
    (μ : ℝ → Measure X) (ν : Measure Z) [IsFiniteMeasure ν] (kernel : ℝ → ℝ → X → X → ℝ)
    (heat : ForwardHeatData T C μ g.scalar g.ricciNorm kernel)
    (fibres : ∀ t ∈ Ico 0 T, FibreSlice Y Z (μ t) ν (g.ricciNorm t) K m)
    (initial : ∀ x, |g.scalar 0 x| ≤ M₀)
    (slice_continuous : ∀ t ∈ Ico 0 T, Continuous (g.riemannNorm t))
    (cap : ShrinkingCapData T g.riemannNorm) :
    CurvatureConclusion g (M₀ + 12*C ^ (1/3 : ℝ)*(sliceBound ν K) ^ (1/3 : ℝ)*T ^ (1/6 : ℝ)) := by
  have hscalar := scalar_bound_of_forward_heat heat hC (sliceBound_nonneg ν hK.le) initial
    (fun t ht => (fibres t ht).bound hK hm)
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    have hlo : ∀ᶠ t in 𝓝[<] T, 0 < t := (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds
    exact (hlo.and self_mem_nhdsWithin).mono fun _ h => ⟨h.1.le, h.2⟩
  have hmajor : ∀ᶠ t in 𝓝[<] T, |cap.ambient t| ≤ g.peak t := by
    filter_upwards [hnear, cap.sectional_bound] with t ht h
    exact h.trans (le_csSup (isCompact_range (slice_continuous t ht)).bddAbove
      (mem_range_self (cap.point t)))
  have hpeak := gauss_blowup_of_gap cap.gap_pos cap.scale_zero cap.scale_pos cap.intrinsic_gap
    cap.ii11_small cap.ii22_small cap.ii12_small cap.gauss hmajor
  exact ⟨hscalar, hpeak, no_continuous_curvature_extension hT hpeak⟩

end Ricci5
