import Ricci5.KummerA1MatrixProduct

/-! # Bilinear metric pairings and a uniform lower bound -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}


def form (g : Matrix ι ι ℝ) (v w : ι → ℝ) : ℝ := v ⬝ᵥ (g *ᵥ w)
def lowerBound (g : Matrix ι ι ℝ) (m : ℝ) :=
  ∀ v : ι → ℝ, m * (∑ i, v i ^ 2) ≤ form g v v
def Elliptic (D : Set Y) (G : MF ι) :=
  ∃ m, 0 < m ∧ ∀ z ∈ D, lowerBound (mat G z) m

theorem Elliptic.restrict (h : Elliptic D G) (c : D' ⊆ D) : Elliptic D' G := by
  obtain ⟨m,p,g⟩ := h; exact ⟨m,p,fun _ e => g _ (c e)⟩

theorem form_eq (g : Matrix ι ι ℝ) (v w : ι → ℝ) :
    form g v w = ∑ i, ∑ j, v i * (g i j * w j) := by
  simp only [form,Matrix.mulVec,dotProduct,Finset.mul_sum]

theorem form_transpose (g : Matrix ι ι ℝ) (v w : ι → ℝ) :
    form g v w = form gᵀ w v := by
  rw [form,form,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose,dotProduct_comm]

theorem Sym.pair (s : Sym D G) (e : z ∈ D) (v w : ι → ℝ) :
    form (mat G z) v w = form (mat G z) w v := by
  rw [form_transpose,s.tr e]

theorem form_columns (g B C : Matrix ι ι ℝ) (i j : ι) :
    (Bᵀ * g * C) i j = form g (fun p => B p i) (fun p => C p j) := by
  rw [Matrix.mul_assoc]; rfl

variable [DecidableEq ι]

def basisV (i : ι) : ι → ℝ := fun j => if j=i then 1 else 0
@[simp] theorem form_basis (g : Matrix ι ι ℝ) (i j : ι) :
    form g (basisV i) (basisV j) = g i j := by
  simp [form_eq,basisV,ite_mul,mul_ite]

omit [DecidableEq ι] in
theorem lowerBound.coord {m : ℝ} {g : Matrix ι ι ℝ} (h : lowerBound g m)
    (p : 0 ≤ m) (v : ι → ℝ) (i : ι) : m*(v i)^2 ≤ form g v v :=
  (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) p).trans (h v)

theorem Elliptic.diag (h : Elliptic D G) (i : ι) : Positive D (G i i) := by
  obtain ⟨m,p,l⟩ := h
  refine ⟨m,p,fun z e => ?_⟩
  have r := (l z e).coord p.le (basisV i) i
  rw [form_basis] at r
  simpa [basisV] using r

end Ricci5.Kummer.AxisChart
