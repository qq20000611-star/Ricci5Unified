import Ricci5.KummerB4Local

/-! # Scaled nonlinear comparison in the two norms -/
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

structure Sound (o : Box I X) (d : Grid I) : Prop where
  old : Base.Accept o.z.actual o.v o.r₀ d
  new : Base.Accept o.z.actual (fun i => o.v i + o.cut i) o.r d

namespace Data
variable (h : o.Data d p C)
include h
variable (j : o.Sound d) (a : Frame X ι) (x y : Space X)
include j

theorem response :
    H d (fun i => (p i).correction (C i)) (o.response a x y) := by
  have e := Base.correction_bound a x y (t:=o.z.rate) h.near j.new j.old
    h.regular h.cut_bound (C:=1+1) fun i => add_le_add (p i).reg_le (p i).omega_le
  rw [h.ratio] at e
  exact e

theorem fine :
    H d (Scale.innerBudget ∘ p) (o.response a x y) :=
  (h.response j a x y).weaken 7 (by norm_num) fun i =>
    (p i).correction_gain (h.taper i) (h.tube i)

theorem paired :
    H d (fun i => (p i).s^2*(p i).pairBudget) (o.response a x y) :=
  (h.response j a x y).weaken 7 (by norm_num) fun i =>
    ((p i).correction_pair (h.taper i)).trans
      (mul_le_mul_of_nonneg_left (p i).pair_extra (by norm_num))

theorem coarse (e : ∀ i, o.old a x y i = o.flat a x y i) :
    H d (Scale.omega ∘ p) (o.all a x y (o.flat a x y)) := by
  have z := (h.fine j a x y).mono (u:=Scale.omega ∘ p) fun i =>
    mul_le_of_le_one_left (p i).omega_pos.le (p i).gain_le
  refine (z.add (h.commutator a x y)).congr ?_
  intro i
  unfold Box.response all
  rw [e]
  abel

omit j h in
theorem full (e : ∀ i, o.κ i = Cutoff.full) (F : Points I → ℝ) :
    ∀ i, o.response a x y i + (o.old a x y i - F i) = o.all a x y F i := by
  intro i
  simp only [Box.response,all,χ,lin,cut,e,Cutoff.full_apply]
  change _ = _ - (1:ℝ) * _
  rw [one_mul]; abel
end Data

end Box

end Ricci5.Kummer.Residual
