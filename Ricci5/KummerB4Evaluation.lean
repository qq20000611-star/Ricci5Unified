import Ricci5.KummerB4Retain
import Ricci5.KummerB4PhaseBound

/-! # Reading the physical tensor and principal term in a scaled split chart -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Transfer z K E (Form (Space X))} {R P : J → Form (Space X)} {S : K → E}
    {o : Box I X} {C : I → ℝ}

structure Evaluation (g : Mesh I J) (a : Frame X ι) (z : J → Zone) (o : Box I X)
    (C : I → ℝ) (R P : J → Form (Space X)) : Prop where
  data : o.Data g.d g.p C
  admissible : o.Sound g.d
  combined : ∀ x y i, o.val a x y i = g.read R x y i
  heat : ∀ x y i, o.lin a x y o.w i = g.read P x y i
  embedding : ∀ i, o.χ i = (z (g.point i)).χ

namespace Evaluation
variable (u : Evaluation g a z o C R P)
include u
theorem defect (T : Transfer z K E (Form (Space X))) (S : K → E) (x y : Space X) (i : Points I) :
    o.all a x y (g.read (T.lift S) x y) i = g.read (T.remainder R S P) x y i := by
  rw [Box.all,u.combined,u.heat,u.embedding]
  simp only [read,Transfer.remainder,sub_apply,smul_apply,smul_eq_mul]
  ring

theorem inner_remainder (h : g.Medium D)
    (κ : ∀ i, o.κ i = Cutoff.full)
    (t : ∀ x y, o.InnerZone a x y g.d g.p (g.read (T.lift S) x y)) :
    g.Bound (inner D) (T.remainder R S P) := by
  apply read_bound a.axial
  intro x y
  have j := (u.data.inner u.admissible x y κ (t x y)).congr (u.defect T S x y)
  apply j.mono
  intro i
  change (g.p i).gain*(g.p i).omega ≤ _ * (cost D _ * ((g.p i).omega/(g.p i).s^2))
  have l := (g.p i).s0
  rw [mul_left_comm,mul_div_cancel₀ _ (pow_ne_zero 2 l.ne')]
  exact mul_le_mul_of_nonneg_right (h.bound i) (g.p i).omega_pos.le

theorem inner_box (h : g.Medium D)
    (κ : ∀ i, o.κ i = Cutoff.full)
    (t : ∀ x y, o.InnerZone a x y g.d g.p (g.read (T.lift S) x y))
    (v : H g.d 1 (fun i => (z (g.point i)).ι)) :
    g.Bound (inner D) (T.interiorError R S P) :=
  (Retains.same g (fun j => (z j).ι)).bound v (u.inner_remainder h κ t)

end Evaluation
end Mesh

end Ricci5.Kummer.Residual
