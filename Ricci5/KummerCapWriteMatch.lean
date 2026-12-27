import Ricci5.KummerCapWriteAxial

/-! # Exact gluing on the two affine charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

theorem compatible (h : 0 < a) (u : Spin) (p : C2) (m : p.1 ≠ 0) (d : Bool) (i j : C2) :
    emission a u (!d) (affineChange p) (fderiv ℂ affineChange p i) (fderiv ℂ affineChange p j) =
      emission a u d p i j := by
  rw [(symmetric _ _ _ _).polar,(symmetric a u d p).polar,← map_add]
  simp only [diag,ALE.compact_change h m]

theorem match_emission (h : 0 < a) (u : Spin) : BoltFrame.Match (emission a u) :=
  fun p m => compatible h u p m false

def axes (v u : Spin) := ALE.trimFactor (radius v) • ALE.localAxes (lift v) u
def put (v u : Spin) := emission (radius v) (axes v u)

theorem matched (h : Mark.Band v) (u : Spin) : BoltFrame.Match (put v u) :=
  match_emission (Real.sqrt_pos.mpr h.pos) _

end Ricci5.CapWrite
