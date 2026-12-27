import Ricci5.KummerB4Bounds

/-! # Rules for addition, components and changes of weight -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    [NormedAddCommGroup G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

namespace H

theorem const (d : Grid I) (a : E) : H d 1 (fun _ => a) := by
  refine ⟨max 1 ‖a‖,le_max_left _ _,?_,?_⟩
  · intro x; simp
  · intro i
    simpa using mul_nonneg ((norm_nonneg a).trans (le_max_right (1:ℝ) _)) (d.nonneg i)

theorem zero (d : Grid I) (hw : ∀ i, 0 ≤ w i) : H d w (fun _ => (0:E)) := by
  exact ⟨1,le_rfl,by simpa using fun x : Points I => hw x.1,
    fun i => by simpa using mul_nonneg (hw i) (d.nonneg i)⟩

variable (h : H d w f)
include h

theorem weaken (C : ℝ) (hc : 1 ≤ C) (e : ∀ i, w i ≤ C * u i) : H d u f := by
  refine ⟨h.cost*C,one_le_mul_of_one_le_of_one_le h.one hc,fun x => (h.val x).trans ?_,
    fun i => (h.diff i).trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (e _) h.pos.le
  · rw [mul_assoc h.cost C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e i) h.pos.le) (d.nonneg _)

theorem bounded {C : ℝ} (e : ∀ i, w i ≤ C) : H d 1 f := by
  apply h.weaken (max 1 C) (le_max_left _ _)
  intro i; simpa using (e i).trans (le_max_right 1 C)

theorem neg : H d w (fun x => -f x) := by
  refine ⟨h.cost,h.one,?_,?_⟩
  · intro x; simpa using h.val x
  · intro i; rw [neg_sub_neg,norm_sub_rev]; exact h.diff _

theorem add (j : H d w g) : H d w (fun x => f x + g x) := by
  refine ⟨h.cost+j.cost,h.one.trans (le_add_of_nonneg_right j.pos.le),?_,?_⟩
  · intro x; rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.val x) (j.val x))
  · intro i; rw [add_sub_add_comm,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.diff i) (j.diff i))

theorem sub (j : H d w g) : H d w (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem add' (j : H d u g) : H d (w+u) (fun x => f x + g x) :=
  (h.mono fun i => le_add_of_nonneg_right (j.nonneg i)).add
    (j.mono fun i => le_add_of_nonneg_left (h.nonneg i))

theorem pair (j : H d w l) : H d w (fun x => (f x,l x)) := by
  refine ⟨max h.cost j.cost,h.one.trans (le_max_left _ _),?_,?_⟩
  · intro x; rw [Prod.norm_def]
    exact max_le ((h.val x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.nonneg _)))
      ((j.val x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.nonneg _)))
  · intro i; rw [Prod.norm_def]
    exact max_le ((h.diff i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.nonneg _)) (d.nonneg i)))
      ((j.diff i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.nonneg _)) (d.nonneg i)))

end H

end Ricci5.Kummer.Residual
