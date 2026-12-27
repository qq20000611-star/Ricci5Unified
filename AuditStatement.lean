import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

/-! A stand-alone library statement without any imports from the project. -/
open Set Filter Topology Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

def ClosedFiveStatement : Prop :=
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin 5 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ,Fin 5 → ℝ) ∞ M) (_ : T2Space M) (_ : CompactSpace M),
      SecondCountableTopology M ∧ ConnectedSpace M ∧ BoundarylessManifold 𝓘(ℝ,Fin 5 → ℝ) M ∧
      ∃ (T : ℝ) (h : 0 < T)
        (S : SolutionOn (I:=𝓘(ℝ,Fin 5 → ℝ)) (M:=M) (.closedOpen 0 T h)),
        IsSolutionOn S ∧
        ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Fin 5 → ℝ))
          (𝓘(ℝ,Fin 5 → ℝ).prod 𝓘(ℝ,(Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ)) ∞
          (fun p : ℝ × M => (⟨p.2, (S.base.metric p.1).inner p.2⟩ :
            TotalSpace ((Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ)
              (fun x => TangentSpace 𝓘(ℝ,Fin 5 → ℝ) x →L[ℝ]
                TangentSpace 𝓘(ℝ,Fin 5 → ℝ) x →L[ℝ] ℝ)))
          (Ico 0 T ×ˢ (univ : Set M)) ∧
        (∀ t ∈ Ico 0 T, ∀ (x : M) (v w : TangentSpace 𝓘(ℝ,Fin 5 → ℝ) x),
          HasDerivWithinAt (fun s => (S.base.metric s).inner x v w)
            (-2 * ricciTensor (I:=𝓘(ℝ,Fin 5 → ℝ)) (S.base.metric t) x v w) (Ico 0 T) t) ∧
        (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
        Tendsto (fun t => sSup (range (fun x : M =>
          tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
          (𝓝[<] T) atTop ∧
        ¬ ∃ (U : ℝ) (d : T < U)
          (R : SolutionOn (I:=𝓘(ℝ,Fin 5 → ℝ)) (M:=M) (.closedOpen 0 U (h.trans d))),
          IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric
#print axioms ClosedFiveStatement
