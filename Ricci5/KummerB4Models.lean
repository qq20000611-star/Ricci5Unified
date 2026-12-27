import Ricci5.KummerB4FreezeBound
import Ricci5.KummerB4Uncut
import Ricci5.KummerB4Perturb
import Ricci5.KummerB4Frozen

/-! # Unspliced, tapered and flat bases in a common trivialization -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

abbrev Gauge (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Space X × Lin (Space X) (Space X)

namespace SliceData
variable {z : SliceData I X}
variable (z : SliceData I X)

def base (l : I → ℝ) (U : Points I → Gauge X) (i : Points I) : Base X :=
  (z.shifted l i,z.stretched l i,sharpBlock (z.k i) (z.r i),z.k i,
    z.twist l i,z.motion l i,z.motionD l i,U i)

def rate (l : I → ℝ) (kt : Points I → ℝ) (i : Points I) :=
  block (kt i) (z.timeD l i)
def flat (k : ℝ) (η : Form X) (r : Sharp X) (U : Gauge X) : Base X :=
  (0,Jet.const (block k η),sharpBlock k r,k,0,0,0,U)

def onAxis (u v : ℝ) : Gauge X := (u • axis,Shift.axisD v)

theorem uncut_eq (a : Frame X ι) (l : I → ℝ) (kt u v : Points I → ℝ)
    (x y : Space X) (i : Points I) :
    Base.baseline a.axial x y (z.base l (fun j => onAxis (u j) (v j)) i) (z.rate l kt i) -
      (kt i - 2*z.k i*v i) * q x * q y =
    z.uncut a l kt u v i x y := (Shift.remainder_apply _ _ _ _ _ _ _ _ _ _ _ _ x y).symm

theorem flat_eq (a : Frame X ι) (k kt : ℝ) (η : Form X) (r : Sharp X)
    (u v : ℝ) (x y : Space X) :
    Base.baseline a.axial x y (flat k η r (onAxis u v)) (block kt 0) =
    (kt - 2*k*v) * q x * q y := by
  unfold Base.baseline Base.evaluate
  rw [Shift.operator,modified_self]
  simp only [flat,Base.shift,Base.metric,Base.sharp,Base.speed,Base.drift,onAxis,
    Shift.zero_split,const_ricci,Shift.evolution]
  simp [Shift.transportRate,lie,Shift.axis_action,Shift.d,Shift.β,Jet.const,Jet.d,
    Jet.val,block_apply]
  ring

end SliceData

end Ricci5.Kummer.Residual
