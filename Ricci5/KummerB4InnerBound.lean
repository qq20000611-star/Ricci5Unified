import Ricci5.KummerB4Response
import Ricci5.KummerB4CapLift

/-! # Smallness of the complete residual on every inner box -/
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

def InnerZone (o : Box I X) (a : Frame X ι) (x y : Space X)
    (d : Grid I) (p : I → Scale) (F : Points I → ℝ) :=
  ((∀ i, (p i).Cap) ∧ o.z.family.Exact a o.z.l ∧ H d (Scale.reg ∘ p) F) ∨
  (Base.Accept o.z.regular o.v o.rF d ∧ F = o.flat a x y ∧
    (o.z.family.Exact a o.z.l ∨ ∀ i, (p i).Outside))

namespace Data
variable (h : o.Data d p C)
include h
variable {a : Frame X ι} (j : o.Sound d) (x y : Space X)
include j
omit j in
theorem reference (t : o.z.family.Exact a o.z.l) :
    H d (Scale.innerBudget ∘ p) (o.ref a x y) := by
  have f := h.geometry
  have u := t.uncut_bound f.scaled f.ratio f.axisSpeed f.deriv o.z.kt x y
  apply u.weaken 2 (by norm_num)
  intro i
  rw [h.ratio]
  exact (p i).axial_gain

theorem inner_cap {F : Points I → ℝ} (f : H d (Scale.reg ∘ p) F)
    (cap : ∀ i, (p i).Cap) (t : o.z.family.Exact a o.z.l) :
    H d (Scale.innerBudget ∘ p) (fun i => o.old a x y i - F i) := by
  have r := (h.geometry.cap_error a x y h.kt h.dq j.old h.regular f).weaken 4
    (u:=Scale.innerBudget ∘ p) (by norm_num) (fun i => (p i).small_reg_diff (cap i))
  exact (r.add (h.reference x y t)).congr fun _ => sub_add_cancel _ _

theorem inner_uncut (k : Base.Accept o.z.regular o.v o.rF d)
    (t : o.z.family.Exact a o.z.l) :
    H d (Scale.innerBudget ∘ p) (fun i => o.old a x y i - o.flat a x y i) := by
  have r := (h.geometry.uncut_lift a x y j.old k h.regular).weaken 3
    (u:=Scale.innerBudget ∘ p) (by norm_num) (fun i => (p i).transfer_gain (h.tube i))
  exact (r.add (h.reference x y t)).congr fun _ => sub_add_cancel _ _

theorem inner_taper (k : Base.Accept o.z.regular o.v o.rF d)
    (t : ∀ i, (p i).Outside) :
    H d (Scale.innerBudget ∘ p) (fun i => o.old a x y i - o.flat a x y i) :=
  (h.geometry.spliced_lift a x y j.old k h.regular).weaken 3 (by norm_num)
    fun i => (p i).splice_gain (t i)

theorem inner {F : Points I → ℝ} (e : ∀ i, o.κ i = Cutoff.full)
    (g : o.InnerZone a x y d p F) : H d (Scale.innerBudget ∘ p) (o.all a x y F) := by
  have r : H d (Scale.innerBudget ∘ p) (fun i => o.old a x y i - F i) := by
    rcases g with ⟨c,t,f⟩ | ⟨k,rfl,t|t⟩
    · exact h.inner_cap j x y f c t
    · exact h.inner_uncut j x y k t
    exact h.inner_taper j x y k t
  exact ((h.fine j a x y).add r).congr (full a x y e F)
end Data

end Box

end Ricci5.Kummer.Residual
