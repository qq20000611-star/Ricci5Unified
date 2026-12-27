import Ricci5.KummerB3Parameters
import Ricci5.KummerB3Estimate
import Ricci5.KummerB3Actual
noncomputable section
open Set Filter Topology Matrix MeasureTheory
namespace Ricci5.Kummer.Projection.Tensor
open Graph Ricci5.PeriodMoments.Harmonic
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Marking μ H ι κ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {p : E → Matrix ι κ ℝ} 

variable {i : ι} {β : κ → ℝ} {z : Axial} {c d : ℝ}
  {u : X → Point} {Z : X → Test} {q : Axial → Matrix ι κ ℝ}

namespace Fibre
variable (h : Fibre μ H q z i β c d u Z)

theorem differential (s : Family h.m p x) (r : PeriodPath h.m) (v : E)
    (velocity : fderiv ℝ s.G x v = deriv r.G 0)
    (W : X → Mat) (e : ∀ y, r.U 0 y = pull (h.test.E y) (W y)) :
    fderiv ℝ (fun t => component i β (p t)) x v = Du μ u Z W := by
  rw [(s.frechet i β).fderiv,s.apply i β r v velocity]
  exact (r.rate_coord i β).unique (h.derivative r W e)

variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]
  [IsFiniteMeasure μ] [CompleteSpace H]

/-- Equation (1) in the Fréchet sense for any parameterization realizing
the prescribed variation of the metric on two-forms. -/
theorem flow_projection (s : Family h.m p x) (r : PeriodPath h.m) (v : E)
    (velocity : fderiv ℝ s.G x v = deriv r.G 0)
    (chart : ∀ y, Coordinate.Realizes (u y))
    (e : ∀ y, r.U 0 y = pull (h.test.E y) (chart y).horizontal) :
    fderiv ℝ (fun t => component i β (p t)) x v =
      scalarOp (scalar i β q) z c d - forcing μ q z i β c u Z := by
  rw [h.differential s r v velocity _ e]
  simp only [Coordinate.Realizes.horizontal_eq]
  exact h.projection

end Fibre
end Ricci5.Kummer.Projection.Tensor
