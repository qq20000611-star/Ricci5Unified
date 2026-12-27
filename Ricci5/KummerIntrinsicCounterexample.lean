import Ricci5.KummerCounterexample
import Ricci5.KummerTotalMetricResult

/-! # The counterexample as a solution on the actual tangent bundle -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace Ricci5.Kummer

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
local notation "𝓘₅" => 𝓘(ℝ,Space5)

/-- A solution in the intrinsic library, maximal even with respect to agreement on
a final subinterval. The carrier is the fixed resolution times the circle. -/
theorem intrinsic_counterexample [FlatShape] :
    ∃ (T : ℝ) (h : 0 < T) (S : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 T h)),
      IsSolutionOn S ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
      Tendsto (fun t => sSup (range (fun x : FiveManifold =>
        tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
        (𝓝[<] T) atTop ∧
      ¬ ∃ (U : ℝ) (d : T < U) (R : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 U (h.trans d))),
        IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric :=
  TotalMetric.intrinsic finite_maximal_bounded_scalar

end Ricci5.Kummer
