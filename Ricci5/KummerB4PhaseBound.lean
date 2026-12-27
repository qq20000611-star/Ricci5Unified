import Ricci5.KummerB4InnerBound
import Ricci5.KummerB4AxialCost

/-! # Cancellation of the entire axial transport before estimating the HH error -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace Box
variable {o : Box I X} {p : I → Scale}
variable {C : I → ℝ}

namespace Data
variable (h : o.Data d p C)
include h
variable {a : Frame X ι} (j : o.Sound d) (x y : X)
include j
theorem exact_phase (t : o.z.family.Exact a o.z.l) :
    H d (fun i => (p i).s^2*(p i).pairBudget) (o.phase a (up x) (up y)
      (o.z.family.axial o.z.u x y o.z.l)) := by
  have r := (h.geometry.cap_error a (up x) (up y) h.kt h.dq j.old h.regular
    (H.zero _ h.regular.nonneg)).weaken 4
    (u:=fun i => (p i).s^2*(p i).pairBudget) (by norm_num) (fun i => (p i).pair_reg_diff)
  refine ((h.paired j a (up x) (up y)).add r).congr fun i => ?_
  unfold Box.response phase old Collar.uncut
  rw [sub_zero,SliceData.exact_HH x y t]
  abel

theorem raw_outside (a : Frame X ι) (t : ∀ i, (p i).Outside) :
    H d (fun i => (p i).s^2*(p i).pairBudget) (o.old a (up x) (up y)) := by
  have u := Base.increment_bound a.axial (up x) (up y) j.old h.regular h.geometry.small.le
  have v := (u.add (h.geometry.flat_cost a (up x) (up y) h.kt h.dq)).mono
    (u:=fun i => (p i).s^2*(p i).pairBudget) (fun i => (p i).pair_reg)
  have r := (h.geometry.tapered a (up x) (up y)).weaken 3
    (u:=fun i => (p i).s^2*(p i).pairBudget) (by norm_num) (fun i =>
      ((p i).pair_ale (t i)).trans (mul_le_mul_of_nonneg_left (p i).pair_extra (by norm_num)))
  refine (v.add r).congr ?_
  intro i
  unfold old Collar.difference
  rw [Base.value_split _ _ _ j.old]
  abel

theorem phase_bound (a : Frame X ι) {z : SliceData I X}
    (e : z = o.z.family ∧ z.Exact a o.z.l ∨
      z.Bounds d (Scale.m ∘ p) ∧ ∀ i, (p i).Outside) :
    H d (fun i => (p i).s^2*(p i).pairBudget) (o.phase a (up x) (up y)
      (z.axial o.z.u x y o.z.l)) := by
  rcases e with ⟨rfl,t⟩|⟨s,t⟩
  · exact h.exact_phase j x y t
  have z₀ := SliceData.exterior_HH x y s h.geometry.axisSpeed h.ratio t
  refine (((h.paired j a (up x) (up y)).add (h.raw_outside j x y a t)).sub z₀).congr fun i => ?_
  unfold Box.response phase
  abel
end Data

end Box

end Ricci5.Kummer.Residual
