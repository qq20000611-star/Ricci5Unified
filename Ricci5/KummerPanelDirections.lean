import Ricci5.KummerHorizonCollapse

/-! # All physical stage directions lie in a fixed compact subset of the allowed band -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

open Horizon Kummer.PeriodFrame Mark
open Main.Setup

theorem directions_of (i : Stage s) (t : ℝ) (y : Circle) : face (i.path t y) ∈ directions := by
  let u : Terminal.Point := (stamp s.slab i.T t,(y : ℂ).arg)
  have m : u ∈ s.domain := stamp_mem i.cut t
  have a := size_pos m i.small i.phase
  have b := size_lower m i.small i.phase
  change face (s.period i.l i.H u) ∈ directions
  apply to_directions a
  rw [abs_div,abs_of_pos a,div_le_iff₀ a]
  linarith only [a,b,Main.Setup.vertical m i.small i.phase]

end Stage

end Ricci5.Panel
