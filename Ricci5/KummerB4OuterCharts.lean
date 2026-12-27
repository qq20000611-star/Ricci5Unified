import Ricci5.KummerB4InnerCharts
import Ricci5.KummerB4ShellBound

/-! # Chart estimates up to both boundaries of the shell -/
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
def OuterData (g : Mesh I J) (a : Frame X ι) (z : J → Zone)
    (R L P : J → Form (Space X)) :=
  ∃ o C,
    Evaluation g a z o C R P ∧ (∀ i, (g.p i).Outer) ∧
    g.Marked a o L ∧
    o.z.actual = o.z.regular ∧ o.z.rate = o.z.regularRate ∧ o.r₀ = o.rF

def OuterPatch (g : Mesh I J) (a : Frame X ι) (z : J → Zone)
    (R L P : J → Form (Space X)) :=
  (∀ i, (z (g.point i)).ι = 1 ∨ (z (g.point i)).Far) ∨
    H g.d 1 (fun i => (z (g.point i)).ι) ∧
    ∃ q, g.Retains q (fun j => 1-(z j).ι) ∧ q.OuterData a z R L P

theorem OuterPatch.disjoint {L : J → Form (Space X)}
    (h : ∀ i, ¬(z (g.point i)).Shell) : g.OuterPatch a z R L P := by
  left
  intro i
  by_cases e : (z (g.point i)).Far
  · exact Or.inr e
  exact Or.inl ((z _).inside (le_of_not_ge fun h₁ => h i ⟨h₁,le_of_not_ge e⟩))

theorem OuterPatch.bound {α β : ℝ} (h : g.Medium D) (pα : α ≤ 1/40) (pβ : β ≤ 1/40)
    (e : Exterior a z R (T.lift S)) (u : g.OuterPatch a z R (T.lift S) P) :
    g.Bound (outer D α β) (T.shellError R S P) := by
  rcases u with zero|⟨v,q,keep,o,C,r,t,m,k,l,b⟩
  · apply vanish (fun i => mul_nonneg ((g.p i).gain_pos.le.trans (h.bound i))
      ((g.p i).tail_pos α β).le)
    intro i
    rcases zero i with q|q
    · rw [Transfer.shellError,q,sub_self,zero_smul]
    rw [Transfer.shellError,Transfer.remainder,e.matching _ q,(z _).vanish q,
      zero_smul,sub_self,sub_zero,smul_zero]
  exact keep.bound ((H.const g.d 1).sub v)
    (r.shell_remainder (keep.medium h) pα pβ t k l b m.value)

def Atlas (g : Mesh I J) (mode : ∀ {U : Type _}, Mesh U J → Prop) :=
  ∃ (n : ℕ) (s : Fin n → I → Prop), (∀ i, ∃ j, s j i) ∧
    ∀ j, mode (g.restrict (s j))

omit [NormedSpace ℝ E] in
theorem Atlas.bound {mode : ∀ {U : Type _}, Mesh U J → Prop}
    {W : Scale → ℝ} {F : J → E} (h : g.Medium D) (u : g.Atlas mode)
    (e : ∀ {U : Type _} {q : Mesh U J}, q.Medium D → mode q → q.Bound W F) :
    g.Bound W F := by
  obtain ⟨n,s,t,k⟩ := u
  exact merge s t fun j => e (h.piece _) (k j)
end Mesh

end Ricci5.Kummer.Residual
