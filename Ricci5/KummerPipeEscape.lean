import Ricci5.KummerPipeProfile

/-! # A strict barrier at the normal axis and spatial infinity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

def lead (j : Ix) : ℝ := if j=0 then 2 else 0

theorem axial (x : E) (j : Ix) :
    Curves (fun t : ℝ => ((x+t • e j) 0)^2) (lead j) := by
  by_cases h : j = 0
  · subst j
    have k : Curves (fun t : ℝ => (x 0 + t)^2) 2 := by
      refine ⟨fun t => 2*(x 0 + t),Eventually.of_forall fun t => ?_,?_⟩
      · simpa using! (((hasDerivAt_id' t).const_add (x 0)).pow 2)
      simpa using! (((hasDerivAt_id' (0:ℝ)).const_add (x 0)).const_mul 2)
    simpa [e,lead] using! k
  simpa [e,lead,h] using! (Curves.constant ((x 0)^2))

def entry (x : E) (i : Ix) := curvature 1 (hit x i) (tick i) (‖off x‖^2) + lead i

theorem entries (h : z ∈ side T) : ∑ i, entry z.2 i = 10 := by
  rw [show (∑ i, entry z.2 i) = _ from Finset.sum_add_distrib]
  rw [total_curvature z.2 (norm_pos_iff.mp h.2)]
  norm_num [lead]

theorem step (h : z ∈ side T) (j : Ix) :
    Curves (fun t => drift (z.1,z.2+t • e j)) (entry z.2 j) := by
  have a := bubble_derivative (P:=fun t : ℝ => ‖off (z.2+t • e j)‖^2)
    (by simpa using (sq_pos_of_pos h.2).ne') (radius_line z.2 j) 1
  simp only [zero_smul,add_zero] at a
  exact (sum a (axial z.2 j)).addConst (11*z.1)

theorem time (z : Y) : HasDerivAt (fun t => drift (t,z.2)) 11 z.1 := by
  simpa only [drift,mul_one] using!
    (((hasDerivAt_id' z.1).const_mul 11).const_add (bubble 1 (‖off z.2‖^2)+(z.2 0)^2))

end Ricci5.Pipe
