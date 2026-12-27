import Ricci5.KummerB4Components
import Ricci5.KummerB4RemoveScale

/-! # Combining uniform pair estimates across a finite cover -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I M E : Type*} [NormedAddCommGroup E] {d : Grid I} {w : I → ℝ}
    {f : Points I → E}

def Grid.restrict (d : Grid I) (B : I → Prop) : Grid {i // B i} :=
  ⟨fun j => d.gap j.val, fun j => d.nonneg j.val⟩
def subPair (B : I → Prop) (i : Points {i // B i}) : Points I := (i.1.val,i.2)
def H.On (d : Grid I) (w : I → ℝ) (f : Points I → E) (B : I → Prop) :=
  H (d.restrict B) (w ∘ Subtype.val) (f ∘ subPair B)

theorem H.cover [Fintype M] (B : M → I → Prop) (e : ∀ i, ∃ j, B j i)
    (h : ∀ j, H.On d w f (B j)) : H d w f := by
  classical
  let k (j) := H.cost (h j)
  let C := 1 + ∑ j, k j
  have hi : ∀ j, 0 ≤ k j := fun j => (H.pos (h j)).le
  have c : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hi j))
  have l (j) : k j ≤ C := (Finset.single_le_sum (f:=k) (fun j _ => hi j)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,c,?_,?_⟩
  · rintro ⟨i,b⟩
    obtain ⟨j,t⟩ := e i
    exact (H.val (h j) (⟨i,t⟩,b)).trans (mul_le_mul_of_nonneg_right (l j)
      (H.nonneg (h j) ⟨i,t⟩))
  intro i
  obtain ⟨j,t⟩ := e i
  exact (H.diff (h j) ⟨i,t⟩).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (l j) (H.nonneg (h j) ⟨i,t⟩)) (d.nonneg i))

end Ricci5.Kummer.Residual
