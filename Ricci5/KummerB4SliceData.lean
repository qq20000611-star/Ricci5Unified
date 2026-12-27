import Ricci5.KummerB4SmoothSlow
import Ricci5.KummerB4SmoothMaterial
import Ricci5.KummerB4Weight

/-! # Mixed chart hypotheses with axial radius L and transverse radius s -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

/-- Spatial components before the axial rescaling. All coefficients are measured
    with their physical tensor sizes in the product trivialization.
    The shift field has the axial factor removed. The three time data
    have the parabolic factor removed. -/
structure SliceData (I X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  g : Points I → Jet (Space X)
  b : Points I → Shift X
  k : Points I → ℝ
  r : Points I → Sharp X
  dt : Points I → Form X
  F : Points I → X
  c : Points I → X
  dc : Points I → Lin (Space X) X

namespace SliceData
variable {z : SliceData I X}
variable (z : SliceData I X)
structure Bounds (d : Grid I) (m : I → ℝ) : Prop where
  decay : ∀ i, m i ≤ 1
  lapse : H d 1 z.k
  dual : H d 1 z.r
  slice : Nearby d m z.g (fun i => (z.g i).leaf.product (z.k i))
  shear : H d m z.b
  time : H d m z.dt
  force : H d m z.F
  vector : H d m z.c
  vertical : H d m z.dc

def stretched (l : I → ℝ) (i : Points I) := (z.g i).slow (l i.1)
def shifted (l : I → ℝ) (i : Points I) := (z.b i).slow (l i.1)
def timeD (l : I → ℝ) (i : Points I) := (l i.1)^2 • z.dt i
def twist (l : I → ℝ) (i : Points I) := (l i.1)^2 • z.F i
def motion (l : I → ℝ) (i : Points I) := (l i.1)^2 • z.c i
def motionD (l : I → ℝ) (i : Points I) := (l i.1)^2 • z.dc i

end SliceData

end Ricci5.Kummer.Residual
