import Ricci5.KummerB4Evaluation

/-! # The full commutator on the overlap has the prescribed Y-tail weight -/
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

namespace Evaluation
variable (u : Evaluation g a z o C R P)
include u
theorem shell_remainder {α β : ℝ} (h : g.Medium D) (uα : α ≤ 1/40) (uβ : β ≤ 1/40)
    (t : ∀ i, (g.p i).Outer)
    (s : o.z.actual = o.z.regular) (r : o.z.rate = o.z.regularRate) (b : o.r₀ = o.rF)
    (l : ∀ x y, g.read (T.lift S) x y = o.flat a x y) :
    g.Bound (outer D α β) (T.remainder R S P) := by
  apply read_bound a.axial
  intro x y
  have e : ∀ i, o.old a x y i = o.flat a x y i := by
    intro i
    rw [Box.old,s,r,b,Box.flat]
  have z₀ := u.data.coarse u.admissible a x y e
  rw [←l] at z₀
  have j := z₀.congr (u.defect T S x y)
  apply j.mono
  intro i
  exact ((g.p i).outer_cost uα uβ (t i)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.bound i)
      ((g.p i).tail_pos α β).le) (sq_nonneg _))

theorem shell_box {α β : ℝ} (h : g.Medium D) (uα : α ≤ 1/40) (uβ : β ≤ 1/40)
    (t : ∀ i, (g.p i).Outer)
    (s : o.z.actual = o.z.regular) (r : o.z.rate = o.z.regularRate) (b : o.r₀ = o.rF)
    (l : ∀ x y, g.read (T.lift S) x y = o.flat a x y)
    (v : H g.d 1 (fun i => (z (g.point i)).ι)) :
    g.Bound (outer D α β) (T.shellError R S P) :=
  (Retains.same g (fun j => 1 - (z j).ι)).bound ((H.const g.d 1).sub v)
    (u.shell_remainder h uα uβ t s r b l)

end Evaluation
end Mesh

end Ricci5.Kummer.Residual
