import Ricci5.KummerPipeShift

/-! # Uniqueness in the critical neck weight for both possible past endpoints -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

theorem ancient (h : Limit false T M F) (v : z ∈ area false T) : F z ≤ 0 := by
  have t : Tendsto (fun r : ℝ => ‖off z.2‖^2 + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (sq_nonneg _)) tendsto_id
  apply ge_of_tendsto ((tendsto_const_nhds (x:=M)).div_atTop (Real.tendsto_sqrt_atTop.comp t))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r e
  have q := h.trial (a:=z.1-r) (t:=r) (by simp) (by linarith [v.1])
  have m : (r,z.2) ∈ side r := ⟨⟨e,le_rfl⟩,v.2.2⟩
  have a := q.compare h.nn (fun x u => q.bound (0,x) ⟨⟨le_rfl,e⟩,u⟩) m
  simpa [Function.comp_def,Puncture.slide,flow,u,div_eq_mul_inv] using a

variable {b : Bool}

theorem Limit.nonpos (h : Limit b T M F) (v : z ∈ area b T) : F z ≤ 0 := by
  cases b
  · exact ancient h v
  exact initial h v

theorem Limit.zero (h : Limit b T M F) (v : z ∈ area b T) : F z = 0 :=
  le_antisymm (h.nonpos v) (neg_nonpos.mp (h.neg.nonpos v))

end Ricci5.Pipe
