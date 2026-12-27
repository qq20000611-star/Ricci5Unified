import Ricci5.KummerWorldDiffeo
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.SmoothDiffeomorph

/-! # Identifying the smoothly transported slice with the original smooth manifold -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]

local notation "I₅" => 𝓘(ℝ,Space5)

open DifferentialGeometry.Topology.Manifold.SmoothApproximation
variable [CompactSpace X] [T2Space X]

def Seed.ofDiffeomorph (k : s ∈ U) (d : Diffeomorph I₅ I₅ M (Fibre D k) ∞) :
    Seed D s M where
  time := k
  label := d.toEquiv
  start := by
    intro p x a
    let q := d ((chartAt Space5 p).symm x)
    have b := mem_chart_source Space5 q
    apply initial (P:=display d p q) k (Fibre.mem D k q) (display_smooth d.contMDiff a b)
      (display_unit (d:=d) a b)
    have v := d.continuous.continuousAt.comp ((chartAt Space5 p).symm.continuousAt a)
    filter_upwards [v.eventually ((chartAt Space5 q).open_source.mem_nhds b)] with y h
    exact ⟨h,rfl⟩

theorem Marking.seed [CompactSpace M] [T2Space M] (r : Marking D s M) (k : s ∈ U) :
    Nonempty (Seed D s M) := by
  obtain ⟨d⟩ := nonempty_diffeomorph_of_diffeomorph 1 le_rfl (r.diffeo k)
  exact ⟨Seed.ofDiffeomorph k d⟩

end Ricci5.World
