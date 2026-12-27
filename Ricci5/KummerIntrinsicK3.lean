import Ricci5.KummerIntrinsicConclude
import Ricci5.KummerFiveManifold

/-! # Application to Kummer K3 times the circle with the fixed project atlas -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 240000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open LocalMetric Kummer
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
variable [FlatShape] {T C K : ℝ} {p : 0 < T}
  {S : SolutionOn (I:=𝓘(ℝ,Space5)) (M:=FiveManifold) (.closedOpen 0 T p)}
  {w : ℝ → FiveManifold → ℝ}

theorem kummer_of_estimates (h : IsSolutionOn S) (v : Barrier.Potential S w C K)
    {A : ℝ → MetricField} {x : ℝ → Space5} {a : ℝ → ℝ} {y : ℝ → FiveManifold}
    {F : ℝ → Space5 → Space5} (c : Bounds T A x a)
    (iso : ∀ᶠ t in 𝓝[<] T, Low (A t) (read (S.base.metric t) (y t)) (F t) (x t))
    (base : ∀ᶠ t in 𝓝[<] T, F t (x t) = chartAt Space5 (y t) (y t))
    (jet : ∀ᶠ t in 𝓝[<] T, Tangential (A t) (x t 0) (tailCov (x t))) :
    FiniteMaximalBoundedScalarOn FiveManifold :=
  conclude (y:=y) h v c iso base jet

end Ricci5.Intrinsic
