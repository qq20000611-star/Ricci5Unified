import Ricci5.KummerTotalMetricFamily
import Ricci5.KummerTotalPDE
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity

/-! # An intrinsic solution of the Ricci flow on the full time interval -/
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

variable (g : ChartRicciFlow M T)

variable [T2Space M] (h : 0 < T)

def solution : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 T h) :=
  { base := { metric := family g h } }

theorem solves : IsSolutionOn (solution g h) := by
  apply isSolutionOn_of_joint_metric (.closedOpen 0 T h) (uniqueDiffOn_Ico 0 T)
    (family g h) (smooth g h)
  intro t k x v w
  exact TotalPDE.evolution_including_initial g (family g h) (read g h)
    ⟨k.1.le,k.2⟩ x v w

end Ricci5.TotalMetric
