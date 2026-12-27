import Ricci5.KummerB4ReturnMap
import Ricci5.KummerB4ShellSupport

/-! # Uniform Y-tail estimate on the regular orbifold -/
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
variable [FiniteDimensional ℝ E] {α β : ℝ} {l : Mesh M K}

def ImagePatch (l : Mesh M K) (a : Frame X ι) (T : Transfer z K E (Form (Space X)))
    (R : J → Form (Space X)) (S : K → E) (P : J → Form (Space X)) :=
  (∀ i, ¬ T.active (l.point i)) ∨ ∃ q, T.InverseOn l q ∧ q.OuterPatch a z R (T.lift S) P

omit [FiniteDimensional ℝ E] in
theorem ImagePatch.disjoint (h : ∀ i, ¬T.image (l.point i)) :
    l.ImagePatch a T R S P :=
  Or.inl fun i b => h i (T.active_image b)

theorem ImagePatch.bound (h : l.Medium D) (pα : α ≤ 1/40) (pβ : β ≤ 1/40)
    (e : Exterior a z R (T.lift S)) (u : l.ImagePatch a T R S P) :
    l.Bound (outer D α β) (T.exteriorError R S P) := by
  rcases u with t|⟨q,m,v⟩
  · exact vanish (fun i => mul_nonneg ((l.p i).gain_pos.le.trans (h.bound i))
      ((l.p i).tail_pos α β).le) fun i => T.exterior_active R S P e.matching _ (t i)
  have s : q.Medium D := ⟨h.1, by rw [m.2.1]; exact h.2⟩
  exact m.bound (T.shell_support R S P e.matching) (v.bound s pα pβ e)

structure Input (g : Mesh I J) (l : Mesh M K) (a : Frame X ι)
    (T : Transfer z K E (Form (Space X))) (R : J → Form (Space X))
    (S : K → E) (P : J → Form (Space X)) (D α β : ℝ) : Prop where
  exponent : 0 < α ∧ α < 1/40 ∧ 0 < β ∧ β < 1/40
  resolved : g.Medium D
  regular : l.Medium D
  marks : Exterior a z R (T.lift S)
  inner : g.Atlas (fun y => y.InnerPatch a z R (T.lift S) P)
  outer : l.Atlas (fun y => y.ImagePatch a T R S P)
end Mesh

end Ricci5.Kummer.Residual
