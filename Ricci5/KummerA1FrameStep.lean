import Ricci5.KummerA1Normalize

/-! # Adjoining a column in a uniformly regular orthogonalization -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}
variable {s : Finset ι} {j l : ι} {v w : VF ι}


def adjoin (A : MF ι) (j : ι) (v : VF ι) : MF ι :=
  fun i k => if k=j then v i else A i k

omit [Fintype ι] in
@[simp] theorem adjoin_new (A : MF ι) (j : ι) (v : VF ι) :
    column (adjoin A j v) j = v := by ext; simp [column,adjoin]

omit [Fintype ι] in
theorem adjoin_old (A : MF ι) (v : VF ι) (h : l ≠ j) :
    column (adjoin A j v) l = column A l := by ext; simp [column,adjoin,h]

theorem PartialFrame.step [OpenD D] (p : PartialFrame D a k G A s)
    (g : RM D a k G) (b : Elliptic D G) (y : Sym D G) (u : l ∉ s) :
    PartialFrame D a k G (adjoin A l (normalized G (orthogonalPart G A s l))) (insert l s) := by
  let v := orthogonalPart G A s l
  have n : Positive D (measurePair G v v) := p.positive b u
  have h : ∀ j ∈ s, j ≠ l := fun _ e r => u (r ▸ e)
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases r : j=l
    · subst j; simpa only [adjoin,↓reduceIte] using
        reg_normalized g (p.reg_part g l) n i
    simpa only [adjoin,r,↓reduceIte] using p.reg i j
  · intro i e j q z t
    simp only [Finset.mem_insert,not_or] at e
    rcases Finset.mem_insert.mp q with r|r
    · subst j
      simp [adjoin,normalized,p.off t e.2,basisV,e.1]
    simp [adjoin,h j r,p.supported i e.2 j r z t]
  intro z e i f j q
  rcases Finset.mem_insert.mp f with rfl|c <;> rcases Finset.mem_insert.mp q with rfl|d
  · rw [adjoin_new]
    simpa using normalized_unit n e
  · rw [adjoin_new,adjoin_old _ _ (h j d),y.pair e]
    simpa only [Ne.symm (h j d),↓reduceIte] using normalized_orth (p.part_orth e d _)
  · rw [adjoin_old _ _ (h i c),adjoin_new]
    simpa only [h i c,↓reduceIte] using normalized_orth (p.part_orth e c _)
  rw [adjoin_old _ _ (h i c),adjoin_old _ _ (h j d),p.orth _ e _ c _ d]

end Ricci5.Kummer.AxisChart
