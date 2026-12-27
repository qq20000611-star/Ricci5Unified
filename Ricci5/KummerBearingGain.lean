import Ricci5.KummerBearingParity
import Ricci5.KummerDivisionNeighborhood

/-! # A square gain from small normalized phase jets throughout the far field -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Bearing

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}
open Kummer.Forms
open scoped Quaternion
variable {a : ℝ} {B : ℍ}

variable [FlatShape]

abbrev Point := ℝ × Stroke × C2
abbrev Label := Point × ℝ
def cell (p : Label) := sheet p.1.1 p.2
def data (p : Label) := p.1.2.1
def location (p : Label) := p.1.2.2

variable {l : Point}

theorem germ (k : 0 < flatNorm l.2.2) : Gain.Germ cell data location (l,0) := by
  refine ⟨?_,contDiffAt_fst.snd.fst,contDiffAt_fst.snd.snd,?_⟩
  · exact Gain.change (family k l.1 0 l.2.1.value)
      (g:=fun z : Label => (z.1.1,z.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl
  unfold cell
  rw [at_zero]
  exact Shelter.plain_sound _ _

def free (y z : Canvas.Room) (p : Label) :=
  (cell p |>.input (data p) (location p)).free Canvas.frame y z

theorem smooth (k : 0 < flatNorm l.2.2) (y z : Canvas.Room) :
    ContDiffAt ℝ ∞ (free y z) (l,0) := by
  have h := germ k
  have j := Sheet.Moving.input_smooth h.family h.stroke h.place
  exact Input.free_smooth Canvas.frame y z j h.sound.positive_base

theorem gain (k : 0 < flatNorm l.2.2) (y z : Canvas.Room) :
    Division.Factors (free y z) (fun p => p.2^2) (l,0) := by
  have h := smooth k y z
  refine ⟨Division.twice _,Division.smooth_twice h,Division.second h ?_ ?_⟩
  · exact Eventually.of_forall fun p => by
      simp only [free,cell,at_zero,Shelter.flat]
  have a : ContinuousAt (fun p : Point => (p,(0:ℝ))) l := by fun_prop
  filter_upwards [a.tendsto.eventually
    ((h.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually (by simp))] with p b
  apply Division.even_zero (b.differentiableAt one_ne_zero)
  exact Eventually.of_forall fun t => by simp only [free,cell,data,location,even]

end Ricci5.Bearing
