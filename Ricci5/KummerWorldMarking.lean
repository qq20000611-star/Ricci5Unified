import Ricci5.KummerWorldFibre
import Ricci5.KummerWorldFlow

/-! # A C¹ identification with the initial slice -/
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
open Manifold

structure Marking (D : Strip X U) (s : ℝ) (M : Type*) [TopologicalSpace M] [ChartedSpace Space5 M] where
  identify : M ≃ₜ X
  forward : ∀ A ∈ D.tiles, ∀ p : M, (s,identify p) ∈ A.source →
    ContDiffAt ℝ 1 (fun x => A.code (s,identify ((chartAt Space5 p).symm x))) (chartAt Space5 p p)
  reverse : ∀ A ∈ D.tiles, ∀ p : M, (s,identify p) ∈ A.source →
    ContDiffAt ℝ 1 (fun x => chartAt Space5 p (identify.symm (A.read (s,x)))) (A.code (s,identify p))

namespace Marking
variable (r : Marking D s M) (k : s ∈ U)

def diffeo : Diffeomorph I₅ I₅ M (Fibre D k) 1 where
  toEquiv := r.identify.toEquiv
  contMDiff_toFun := by
    intro p
    apply contMDiffAt_iff.mpr
    refine ⟨r.identify.continuous.continuousAt,?_⟩
    let a : Fibre D k := r.identify p
    exact (r.forward _ (Fibre.mem D k a) p (Fibre.contains D k a)).contDiffWithinAt
  contMDiff_invFun := by
    intro x
    apply contMDiffAt_iff.mpr
    refine ⟨r.identify.symm.continuous.continuousAt,?_⟩
    have w := r.reverse _ (Fibre.mem D k x) (r.identify.symm x)
    rw [r.identify.apply_symm_apply (x : X)] at w
    exact (w (Fibre.contains D k x)).contDiffWithinAt

end Marking

end Ricci5.World
