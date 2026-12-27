import Ricci5.KummerPipeProfile

/-! # Trace of the second derivatives of the radial supersolution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

def speed (z : Y) := -1/(2*Real.sqrt (u z)^3)
def diagonal (z : Y) (i : Ix) := coef (u z) (hit z.2 i) (tick i)

theorem flow_time (h : z ∈ side T) :
    HasDerivAt (fun t => flow (t,z.2)) (speed z) z.1 :=
  derivative (P:=fun t : ℝ => ‖off z.2‖^2 + t) ((hasDerivAt_id' z.1).const_add (‖off z.2‖^2)) (positive h)

theorem flow_axis (h : z ∈ side T) (j : Ix) :
    Curves (fun t => flow (z.1,z.2+t • e j)) (diagonal z j) := by
  let P := fun t : ℝ => ‖off (z.2+t • e j)‖^2 + z.1
  have k : P 0 = u z := by simp [P,u]
  have a := second (P:=P) (b:=hit z.2 j) (c:=tick j)
    (fun t => (radius_line z.2 j t).add_const _) (k.symm ▸ positive h)
  rw [k] at a
  exact a

theorem trace (h : z ∈ side T) : ∑ i, diagonal z i ≤ speed z := by
  simp only [diagonal,coef,Finset.sum_sub_distrib,←Finset.sum_div,
    ←Finset.mul_sum,hit_sum,Outer.tick_sum,speed]
  have b := Real.sqrt_pos.mpr (positive h)
  have m : ‖off z.2‖^2 ≤ Real.sqrt (u z)^2 := by
    rw [Real.sq_sqrt (positive h).le]; exact le_add_of_nonneg_right h.1.1
  field_simp
  nlinarith

end Ricci5.Pipe
