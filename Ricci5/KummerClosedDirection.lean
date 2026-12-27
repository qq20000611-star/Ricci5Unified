import Ricci5.KummerTraceChart
import Ricci5.KummerChartDensity

/-! A fibre direction is read both on the manifold and on a fixed marked
coordinate chart. Constancy of the global volume suffices, without
pointwise stationarity of the local volume element. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal Bundle
namespace Ricci5.CompactFibre
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [I.Boundaryless] [T2Space X] [CompactSpace X] [SigmaCompactSpace X]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {G : ℝ → SmoothRiemannianMetric I X} {t : ℝ}

open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Ricci5.PeriodMoments.PeriodForm
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix)

variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m} {p : CoordinateSpace m}
  {q : CoordinateSpace 4} {A : Fin m}

structure ClosedDirection (M : MetricFamily 4 m) (V : GaugeFamily 4 m)
    (p : CoordinateSpace m) (q : CoordinateSpace 4) (A : Fin m) where
  curves : ℝ → SmoothRiemannianMetric I X
  Y : Cₛ^∞⟮I; E, (TangentSpace I : X → Type _)⟯
  f : C^∞⟮I, X; ℝ⟯
  basis : Frame I X
  reg : MetricFamilyRegularAt (I:=I) curves (p A)
  fix : ∀ᶠ s in 𝓝 (p A), volume (curves s)=volume (curves (p A))
  value : ∀ z, f z=traceTimeDerivMetric (I:=I) curves (p A) z -
    2*divergenceG (I:=I) (curves (p A)) Y z
  data : ∀ z, TraceChart (curves (p A)) basis f z
  α : X
  x : X
  e : Fin 4 ≃ Fin (Module.finrank ℝ E)
  coordinates : CoordinatesAt (curves (p A)) Y α x e (M p) (V A p) q
  family : ∀ᶠ s in 𝓝 (p A), M (coordLine p A s) q =
    (chartGramMatrix (I:=I) (curves s) α x).submatrix e e

theorem ClosedDirection.value_eq (a : ClosedDirection (I:=I) (X:=X) M V p q A)
    (h : RegularAt (M p) q)
    (r : ∀ i j, DifferentiableAt ℝ (fun y => M y q i j) p)
    (w : ∀ i, DifferentiableAt ℝ (fun y => V A p y i) q) :
    fibreTrace (M p) (modes M V A p) q=a.f a.x := by
  have base : a.x ∈ (trivializationAt E (TangentSpace I) a.α).baseSet := a.coordinates.source
  rw [trace_mode h A w,trace_gram a.e
    (fun s => chartGramMatrix (I:=I) (a.curves s) a.α a.x) A h.at_point r a.family,
    a.value,traceTimeDerivMetric_eq_trace_chartGramMatrix a.reg a.α base,
    a.coordinates.divergence h w]

theorem ClosedDirection.zero [ConnectedSpace X]
    (a : ClosedDirection (I:=I) (X:=X) M V p q A)
    (h : RegularAt (M p) q)
    (r : ∀ i j, DifferentiableAt ℝ (fun y => M y q i j) p)
    (w : ∀ i, DifferentiableAt ℝ (fun y => V A p y i) q) :
    fibreTrace (M p) (modes M V A p) q=0 := by
  rw [a.value_eq h r w]
  exact corrected_trace_zero a.reg a.fix a.Y a.f a.value
    (fun z => chart_harmonic _ _ _ (a.data z)) a.x

end Ricci5.CompactFibre
