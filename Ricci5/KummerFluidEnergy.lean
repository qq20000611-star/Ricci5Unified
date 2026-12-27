import Ricci5.KummerWeldState

/-! # The squared norm of the Ricci tensor in the moving frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)

def norm (a : Frame Room Ix) (G : Jet Room) (B : Sharp Room) :=
  ∑ i, ∑ j, ricci a G B (B (a.l i)) (B (a.l j)) * ricci a G B (a.e i) (a.e j)

def energy (G : Weld.State) := norm frame G.g G.B

end Ricci5.Fluid
