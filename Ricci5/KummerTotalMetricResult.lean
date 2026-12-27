import Ricci5.KummerTotalMetricMaximal

/-! # The finite singularity statement in the intrinsic Ricci-flow library -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalMetric

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold
local notation "𝓘₅" => 𝓘(ℝ,Space5)
open Intrinsic (axis back)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘₅ ∞ M]
  {T t : ℝ} {p q x : M} {z : Space5}

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
variable [T2Space M] {D : RealTimeInterval} (S : SolutionOn (I:=𝓘₅) (M:=M) D)

/-- No assumptions about a heat kernel, curvature continuity or a putative extension
are added when passing to the tensor-bundle formulation. -/
theorem intrinsic [CompactSpace M] [Nonempty M] (e : FiniteMaximalBoundedScalarOn M) :
    ∃ (T : ℝ) (h : 0 < T) (S : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 T h)),
      IsSolutionOn S ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
      Tendsto (fun t => sSup (range (fun x : M =>
        tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
        (𝓝[<] T) atTop ∧
      ¬ ∃ (U : ℝ) (d : T < U) (R : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 U (h.trans d))),
        IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric := by
  obtain ⟨T,h,g,⟨B,b⟩,v,-⟩ := e
  have c := diverges g h v
  refine ⟨T,h,solution g h,solves g h,⟨B,?_⟩,c,maximal _ h c⟩
  intro t k x
  rw [scalar g h k]
  exact b t k x

end Ricci5.TotalMetric
