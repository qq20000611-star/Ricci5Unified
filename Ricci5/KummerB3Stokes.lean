import Ricci5.KummerB3Pure
import Ricci5.KummerPeriodNormalFrame

/-! # Realization of the integration calculus by the closed-manifold divergence theorem -/
noncomputable section
open Bundle Manifold Set IsManifold MeasureTheory Filter
open scoped Manifold Topology Bundle ContDiff Matrix
namespace Ricci5.Kummer.Projection.Tensor.Calculus
open Ricci5.PeriodMoments.PeriodForm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Type*} [TopologicalSpace L] {i : ModelWithCorners ℝ E L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace L M] [IsManifold i ∞ M]
  [i.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g : SmoothRiemannianMetric i M) (b : Frame i M)

def riemannian : Calculus (riemannianVolumeMeasure (I:=i) (M:=M) g) where
  vector v := ∃ X : Cₛ^∞⟮i; E, (TangentSpace i : M → Type _)⟯, ∀ x,
    (v x).val = (b x).repr (X x) ∧ (v x).d = fieldDerivative g b X x
  stokes v h := by
    obtain ⟨X,h⟩ := h
    refine Eq.trans ?_ (integral_derivative_trace g b X)
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg Matrix.trace (h x).2)

theorem vector_of_normal (X : Cₛ^∞⟮i; E, (TangentSpace i : M → Type _)⟯)
    (v : M → VectorJet) (a : ∀ x, (v x).val = (b x).repr (X x))
    (n : ∀ x, ∃ (F : NormalExtension g b x) (f : Fin 4 → M → ℝ),
      (∀ᶠ y in 𝓝 x, X y=∑ j, f j y • F.e j y) ∧
        (∀ k j, Rate (b x k) (f j) ((v x).d k j))) :
    (riemannian g b).vector v := by
  refine ⟨X,fun x => ⟨a x,?_⟩⟩
  obtain ⟨F,f,h,k⟩ := n x
  exact (fieldDerivative_of_normal g b X F h k).symm

end Ricci5.Kummer.Projection.Tensor.Calculus
