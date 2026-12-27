import Ricci5.KummerA1Gram

/-! # Orthogonal projection and the pivot lower bound in Gram–Schmidt -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}
variable {s : Finset ι} {j l : ι} {v w : VF ι}


omit [DecidableEq ι] in
theorem form_sub (g : Matrix ι ι ℝ) (u v w : ι → ℝ) :
    form g u (v-w) = form g u v - form g u w := by
  simp only [form,Matrix.mulVec_sub,dotProduct_sub]

omit [DecidableEq ι] in
theorem form_sum (g : Matrix ι ι ℝ) (u : ι → ℝ) (s : Finset ι)
    (v : ι → ι → ℝ) (c : ι → ℝ) :
    form g u (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j * form g u (v j) := by
  simp only [form,Matrix.mulVec_sum,dotProduct_sum,Matrix.mulVec_smul,dotProduct_smul,
    smul_eq_mul]

theorem PartialFrame.part_orth (p : PartialFrame D a k G A s)
    (e : z ∈ D) (h : j ∈ s) (l : ι) :
    form (mat G z) (vector (column A j) z) (vector (orthogonalPart G A s l) z) = 0 := by
  rw [part_eq,form_sub,form_sum,sub_eq_zero,Finset.sum_eq_single_of_mem j h]
  · rw [p.orth z e j h j h]; simp
  intro i u n
  rw [p.orth z e j h i u]
  simp [Ne.symm n]

theorem PartialFrame.off (p : PartialFrame D a k G A s) (e : z ∈ D)
    (h : j ∉ s) (l : ι) : orthogonalPart G A s l j z = basisV l j := by
  apply sub_eq_self.mpr
  exact Finset.sum_eq_zero fun i g => by rw [p.supported j h i g z e,mul_zero]

theorem PartialFrame.positive (p : PartialFrame D a k G A s)
    (g : Elliptic D G) (u : l ∉ s) :
    Positive D (measurePair G (orthogonalPart G A s l) (orthogonalPart G A s l)) := by
  obtain ⟨m,h,b⟩ := g
  refine ⟨m,h,fun z e => ?_⟩
  have r := (b z e).coord h.le (vector (orthogonalPart G A s l) z) l
  have q : vector (orthogonalPart G A s l) z l = 1 := by
    rw [vector,p.off e u,basisV]; simp
  rw [q,one_pow,mul_one] at r
  exact r

end Ricci5.Kummer.AxisChart
