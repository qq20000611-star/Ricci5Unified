import Ricci5.KummerB4Operations
import Ricci5.KummerB4Count

/-! # From fixed components to a uniform tensor bound -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


variable {d : Grid I} {w : I → ℝ}
open ContinuousLinearMap
theorem H.clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Frame V ι) {F : Points I → Lin V E}
    (h : ∀ x : V, H d w (fun i => F i x)) : H d w F := by
  have b := H.sum (A:=fun j i => (a.l j).smulRight (F i (a.e j)))
    (h 0).nonneg (fun j => (h (a.e j)).linear (smulRightL ℝ V E (a.l j)))
  refine b.congr fun i => ?_
  ext x
  simpa only [sum_apply,smulRight_apply,map_sum,map_smul] using congrArg (F i) (a.expand x)

theorem H.tensor (a : Frame V ι) {F : Points I → Form V}
    (h : ∀ x y : V, H d w (fun i => F i x y)) : H d w F :=
  H.clm a fun x => H.clm a (h x)

end Ricci5.Kummer.Residual
