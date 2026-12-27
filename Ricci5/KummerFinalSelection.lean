import Ricci5.KummerFluxBound
import Ricci5.KummerFluidCurved
import Ricci5.KummerWorldEndpoint

/-! # Simultaneous solutions with weighted curvature control and a smooth marked heat atlas -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Final

open Kummer Kummer.Main
open Nonlinear (Solution)
open Epoch (stop)
open Weld (atlas)
variable [FlatShape] {L : Setup} {l : ℝ}

/-- Both estimates apply to the same fixed point, for a whole interval of parameters. -/
theorem solutions :
    ∃ L : Setup, ∀ᶠ l in 𝓝[>] (0:ℝ), ∃ s₀ : Solution L l,
      Covering.Identified s₀ ∧ Covering.Energy s₀ 1 := by
  obtain ⟨L,e⟩ := Nonlinear.exists_branch
  refine ⟨L,?_⟩
  filter_upwards [e,Flux.small L] with l d b
  obtain ⟨s₀⟩ := d
  exact ⟨s₀,Fluid.curved s₀,b s₀⟩

/-- Start at the midpoint of the open interval to obtain a regular initial slice. -/
theorem flow (s₀ : Solution L l)
    (b : ∀ t ∈ Ioo 0 (stop L), ∃ M, World.Bounded (atlas s₀).atlas t M)
    (c : World.Escape (atlas s₀).atlas (stop L)) :
    FiniteMaximalBoundedScalarOn FiveManifold := by
  have k : stop L / 2 ∈ Ioo 0 (stop L) :=
    ⟨half_pos (Epoch.positive L),half_lt_self (Epoch.positive L)⟩
  obtain ⟨_,u⟩ := b _ k
  exact World.endpoint (Weld.marked s₀ _).label k u c

end Ricci5.Final
