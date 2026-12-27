import Ricci5.KummerFinalSelection
import Ricci5.KummerCliff

/-! # Identification, weighted Ricci control and curvature escape on the same family -/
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

theorem prepared :
    ∃ L : Setup, ∀ᶠ l in 𝓝[>] (0:ℝ), ∃ s₀ : Solution L l,
      Covering.Identified s₀ ∧ Covering.Energy s₀ 1 ∧
      World.Escape (atlas s₀).atlas (stop L) := by
  obtain ⟨L,h⟩ := solutions
  refine ⟨L,?_⟩
  filter_upwards [h] with l e
  obtain ⟨s₀,k,b⟩ := e
  exact ⟨s₀,k,b,Cliff.escape s₀⟩

end Ricci5.Final
