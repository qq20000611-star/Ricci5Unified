import Ricci5.KummerB3Fibre

/-! # The exact conditional period equation (B3.1) -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

/-- Explicit forcing after both cancellations. The unweighted linear
terms D_t w and D_z² w have disappeared. The nonlinear residual can still
include a second derivative multiplied by a perturbation. -/
def forcing (μ : Measure X) (p : Axial → Matrix ι κ ℝ) (z : Axial)
    (i : ι) (β : κ → ℝ) (c : ℝ) (u : X → Point) (Z : X → Test) :=
  (1/2:ℝ)*(∫ x, forcingDensity (u x) (Z x) ∂μ) -
    c * component i β (correction (p z) (velocity p z))

namespace Fibre
variable {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ} {z : Axial} {c d : ℝ}
  {u : X → Point} {Z : X → Test} (h : Fibre μ H p z i β c d u Z)
variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] [CompleteSpace H]

include h in
/-- The exact integral identity, independent of a residual germ. -/
theorem projection :
    Du μ u Z (fun x => .of (u x).residual) =
      scalarOp (scalar i β p) z c d - forcing μ p z i β c u Z := by
  have eq := h.phase.projection h.coeff h.drift h.residual_integrable h.baseline_integrable
    h.test.pure.1 h.test.pure.2
  rw [Du,eq,mul_add,h.baseline,scalarOp,h.alongT.rate,h.alongZ.scalar_acceleration h.axial,
    h.alongZ.scalar_rate,forcing]
  ring

/-- The answer is independent of the residual path and of its higher jets. -/
theorem independent (r : PeriodPath h.m)
    (matchJet : ∀ x, r.U 0 x = pull (h.test.E x) (.of (u x).residual)) :
    HasDerivAt (r.coord i β)
      (scalarOp (scalar i β p) z c d - forcing μ p z i β c u Z) 0 := by
  rw [← h.projection]
  exact h.derivative r _ matchJet

end Fibre
end Ricci5.Kummer.Projection.Tensor
