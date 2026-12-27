import Ricci5.KummerB4Mark

/-! # The physical inner bound including overlap boxes -/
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
def InnerData (g : Mesh I J) (a : Frame X ι) (z : J → Zone)
    (R L P : J → Form (Space X)) :=
  ∃ o C,
    Evaluation g a z o C R P ∧ (∀ i, o.κ i = Cutoff.full) ∧
      (((∀ i, (g.p i).Cap) ∧ o.z.family.Exact a o.z.l ∧
        H g.d (Scale.reg ∘ g.p) (fun i => (g.p i.1).s^2 • L (g.point i))) ∨
       (Base.Accept o.z.regular o.v o.rF g.d ∧ g.Marked a o L ∧
        (o.z.family.Exact a o.z.l ∨ ∀ i, (g.p i).Outside)))

def InnerPatch (g : Mesh I J) (a : Frame X ι) (z : J → Zone)
    (R L P : J → Form (Space X)) :=
  (∀ i, (z (g.point i)).ι = 0) ∨
    H g.d 1 (fun i => (z (g.point i)).ι) ∧
    ∃ q, g.Retains q (fun j => (z j).ι) ∧ q.InnerData a z R L P

theorem InnerPatch.disjoint {L : J → Form (Space X)}
    (h : ∀ i, ¬(z (g.point i)).Inner) : g.InnerPatch a z R L P :=
  Or.inl fun i => not_ne_iff.mp (mt (z _).support (h i))

theorem InnerPatch.bound (h : g.Medium D) (u : g.InnerPatch a z R (T.lift S) P) :
    g.Bound (inner D) (T.interiorError R S P) := by
  rcases u with e|⟨v,q,keep,o,C,r,k,t⟩
  · exact vanish (fun i => mul_nonneg ((g.p i).gain_pos.le.trans (h.bound i))
      (g.p i).source_pos.le) fun i => by rw [Transfer.interiorError,e,zero_smul]
  apply keep.bound v
  apply r.inner_remainder (keep.medium h) k
  intro x y
  rcases t with ⟨e,b,l⟩|⟨s,m,t⟩
  · exact Or.inl ⟨e,b,(l.at_const x).at_const y⟩
  exact Or.inr ⟨s,m.value x y,t⟩
end Mesh

end Ricci5.Kummer.Residual
