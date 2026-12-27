import Ricci5.KummerPeriodCurrent
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-! Integrating a prescribed normal-frame covariant first jet on a
closed four-manifold. The frame need not be global or continuous. -/
noncomputable section
open Bundle Manifold Set IsManifold MeasureTheory
open scoped Manifold Topology Bundle ContDiff Matrix
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ E L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace L M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

abbrev Frame (I : ModelWithCorners ℝ E L) (M : Type*) [TopologicalSpace M] [ChartedSpace L M] :=
  (x : M) → Module.Basis (Fin 4) ℝ (TangentSpace I x)

variable (g : SmoothRiemannianMetric I M) (b : Frame I M)
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

def fieldDerivative (x : M) : Mat4 :=
  fun i j => (b x).repr
    ((leviCivitaConnectionOfMetric (I := I) g) (fun y => X y) x (b x i)) j

theorem derivative_trace (x : M) :
    Matrix.trace (fieldDerivative g b X x) = divergenceG (I:=I) g X x := by
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X
    (BoundarylessManifold.isInteriorPoint : x ∈ I.interior M),divergence_eq,
    LinearMap.trace_eq_matrix_trace ℝ (b x)]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

theorem integral_derivative_trace :
    (∫ x, Matrix.trace (fieldDerivative g b X x) ∂riemannianVolumeMeasure (I:=I) (M:=M) g)=0 := by
  simp_rw [derivative_trace]
  exact integral_divergence_eq_zero_of_compact g X

end Ricci5.PeriodMoments.PeriodForm
