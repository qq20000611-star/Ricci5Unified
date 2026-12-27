import Ricci5.KummerShelterSpec

/-! # The shell residual has joint quadratic gain in area and axial scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

theorem gain {l : Label} (m : Allowed l.1) (y z : Canvas.Room) :
    Division.Factors (Gain.free cell data location Canvas.frame y z)
      (fun p => p.2^2 * p.1.2^2) (l,0) := by
  have a := Division.smooth_twice ((germ (l:=l) m).free_smooth Canvas.frame y z 0)
  refine Division.local_product a (Gain.reference (germ m) (ready m) y z) ?_ ?_
  · filter_upwards [continuousAt_fst.tendsto.eventually m.open_at] with p g
    exact vanish (u:=p.1.2.1.dilate p.2) g.1 g.2 _ y z
  intro p
  simp only [Gain.free,Gain.bundleAt,Gain.phase,cell,data,location,Division.neg,even]

end Ricci5.Shelter
