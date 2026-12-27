import Ricci5.KummerIntrinsicEndpoint
import Ricci5.KummerIntrinsicEscape

/-! # Moving-coordinate endpoint criterion for smooth Ricci flows -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Matrix
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M]

variable [T2Space M] [CompactSpace M] {T C K : ℝ} {p : 0 < T}
  {S : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 T p)}
  {w : ℝ → M → ℝ}

open LocalMetric
variable {A : ℝ → MetricField} {x : ℝ → Space5} {a : ℝ → ℝ} {y : ℝ → M}

/-- A comparison at a point. The induced germ and second form are the only
pieces of the original metric which enter the curvature lower bound. -/
def Located (A H : MetricField) (x z : Space5) : Prop :=
  ∃ G F, Matches A G x ∧ MetricChangeAt G H F x ∧ F x = z

theorem close (h : IsSolutionOn S) (v : Barrier.Potential S w C K)
    (b : Probe T A x a)
    (m : ∀ᶠ t in 𝓝[<] T, Located (A t) (read (S.base.metric t) (y t)) (x t)
      (chartAt Space5 (y t) (y t))) : FiniteMaximalBoundedScalarOn M := by
  classical
  let P (t : ℝ) (G : MetricField) := Matches (A t) G (x t) ∧
    LocalMetric.riemannNorm G (x t) = measured S t (y t)
  have r : ∀ᶠ t in 𝓝[<] T, ∃ G, P t G := by
    filter_upwards [m] with t q
    obtain ⟨G,F,c,d,e⟩ := q
    refine ⟨G,c,?_⟩
    rw [d.riemannNorm,e]
    rfl
  let G t := Classical.epsilon (P t)
  have l : ∀ᶠ t in 𝓝[<] T, P t (G t) := r.mono fun _ w => Classical.epsilon_spec w
  exact finite_of_escape (y:=y) h v ((b.escape (G:=G) (l.mono fun _ k => k.1)).congr'
    (l.mono fun _ k => k.2))

end Ricci5.Intrinsic
