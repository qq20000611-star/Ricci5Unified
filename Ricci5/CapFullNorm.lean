import Ricci5.EguchiHansonSymmetricTrace

/-! Orthogonal decomposition of the squared norm in a genuine
orthonormal product frame with one axial and four transverse axes. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.CapHeat

def fullMatrix (x : ℝ) (b : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (Fin.cases (Fin.cases x b) (fun i => Fin.cases (b i) (A i)))

def matrixSquare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j^2

def centre (A : Matrix (Fin 4) (Fin 4) ℝ) := A-(Matrix.trace A/4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

theorem centre_trace (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (centre A)=0 := by
  rw [centre,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
  norm_num

theorem centre_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : Aᵀ=A) :
    (centre A)ᵀ=centre A := by
  simp [centre,h]

theorem norm_decomposition (x : ℝ) (b : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    matrixSquare (fullMatrix x b A) =
      x^2+2*(∑ i,b i^2)+(Matrix.trace A)^2/4+matrixSquare (centre A) := by
  have h : matrixSquare (fullMatrix x b A) =
      x^2+2*(∑ i,b i^2)+matrixSquare A := by
    rw [matrixSquare,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n:=4),fullMatrix,Matrix.of_apply,Fin.cases_zero,
      Fin.cases_succ,Finset.sum_add_distrib,matrixSquare]
    ring
  have e : matrixSquare (centre A)=matrixSquare A-(Matrix.trace A)^2/4 := by
    simp only [matrixSquare,centre,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_four]
    simp (config:={decide:=true})
    ring
  rw [h,e]
  ring

end Ricci5.Kummer.CapHeat
