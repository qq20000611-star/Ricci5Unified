import Ricci5.KummerB3Inverse

/-!
# The split connection of the shifted background

Indices 0 and i.succ mean ν₀ and vertical frame vectors. In a chart
transported by ν₀ the torsion-free comparison connection has only the
four-dimensional Christoffel symbols of γ. Its horizontal Ricci tensor
is Ric(γ). The last slot of a connection tensor is the raised index.
No choice of a coordinate bound for a Christoffel symbol enters here.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

abbrev I := Fin 4
abbrev D := Fin 5
abbrev Mat := Matrix I I ℝ
abbrev Five := Matrix D D ℝ
abbrev Conn (ι : Type*) := ι → ι → ι → ℝ

/-- Ricci tensor change under a symmetric difference C, with derivative
taken in the reference connection. -/
def ricciChange {ι : Type*} [Fintype ι] (C : Conn ι) (dC : ι → Conn ι) (i j : ι) : ℝ :=
  ∑ k, (dC k i j k - dC j i k k +
    ∑ l, (C k l k*C i j l - C j l k*C i k l))

theorem split_sum (f : D → ℝ) : (∑ i, f i) = f 0 + ∑ i : I, f i.succ :=
  Fin.sum_univ_succ f

def block (a : ℝ) (m : Mat) : Five :=
  .of (Fin.cases (Fin.cases a (fun _ => 0)) (fun i => Fin.cases 0 (m i)))
@[simp] theorem block_00 (a : ℝ) (m : Mat) : block a m 0 0 = a := by simp [block]
@[simp] theorem block_0 (a : ℝ) (m : Mat) (i : I) : block a m 0 i.succ = 0 := by simp [block]
@[simp] theorem block_1 (a : ℝ) (m : Mat) (i : I) : block a m i.succ 0 = 0 := by simp [block]
@[simp] theorem block_H (a : ℝ) (m : Mat) (i j : I) :
    block a m i.succ j.succ = m i j := by simp [block]

def vertical (h : Five) : Mat := .of fun i j => h i.succ j.succ
def square (S b : Mat) := S*b*S

structure Slice where
  γ : Mat
  b : Mat
  ℓ : ℝ
  S : Mat
  dS : D → Mat
  T : Mat
  pos : 0 < ℓ
  inverse : b*γ = 1
  sym : bᵀ = b
  symS : Sᵀ = S
  traceS : (b*S).trace = 0
  traceT : (b*T).trace = 0

namespace Slice
variable (m : Slice)
def c := 1/m.ℓ^2
def base := block (m.ℓ^2) m.γ
def dual := block m.c m.b
theorem cpos : 0 < m.c := by have := m.pos; unfold c; positivity

theorem dual_mul : m.dual*m.base = 1 := by
  ext i j
  have h := m.pos
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,dual,base,split_sum,c,Matrix.one_apply,h.ne']
  · exact Ne.symm (Fin.succ_ne_zero _)
  · rename_i i j
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun m.inverse i) j

def raised (i k : I) := (m.b*m.S) k i / 2
def lower (i j : I) := -(m.c*m.S i j)/2
/-- D_z b is −b S b. The spatial covariant derivatives of b vanish. -/
def db : D → Mat := Fin.cases (-(m.b*m.S*m.b)) (fun _ => 0)
def dRaised (a : D) (i k : I) := ((m.db a*m.S) k i + (m.b*m.dS a) k i) / 2
def dLower (a : D) (i j : I) := -(m.c*m.dS a i j)/2

def coefficients (r l : I → I → ℝ) : Conn D :=
  Fin.cases
    (Fin.cases (fun _ => 0) (fun j => Fin.cases 0 (r j)))
    (fun i => Fin.cases (Fin.cases 0 (r i)) (fun j => Fin.cases (l i j) (fun _ => 0)))

/-- Koszul in the orthogonal splitting with spatially constant lapse. -/
def C := coefficients m.raised m.lower
def dC (a : D) := coefficients (m.dRaised a) (m.dLower a)

/-- The spatial Christoffel symbol variation, a tensor. -/
def variation (i j k : I) :=
  (∑ l, m.b k l * (m.dS i.succ j l + m.dS j.succ i l - m.dS l.succ i j))/2

def mixedEnd (i : I) (k l : D) : ℝ :=
  Fin.cases 0 (fun j => Fin.cases 0 (m.variation i j) l) k

theorem trace_raised : (∑ k, m.raised k k) = 0 := by
  unfold raised
  rw [← Finset.sum_div,show (∑ k, (m.b*m.S) k k) = 0 from m.traceS]; norm_num

theorem symmetry_square (i j : I) : square m.S m.b j i = square m.S m.b i j := by
  change (square m.S m.b)ᵀ i j = _
  rw [square,transpose_mul,transpose_mul,m.sym,m.symS,Matrix.mul_assoc]

theorem product (i j : I) : (∑ k, m.lower i k*m.raised j k) =
    -(m.c*square m.S m.b i j)/4 := by
  unfold lower raised square
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.mul_sum,← Finset.sum_neg_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem contracted (i j : I) :
    ricciChange m.C m.dC i.succ j.succ =
      m.dLower 0 i j - ∑ k, m.lower j k*m.raised i k - ∑ k, m.lower i k*m.raised j k := by
  simp [ricciChange,C,dC,coefficients,split_sum,Finset.sum_sub_distrib,
    ← Finset.sum_mul,m.trace_raised,mul_comm (m.raised j _) (m.lower i _)]
  ring

/-- Formula (6) at the baseline, derived directly from Ricci change. -/
theorem ricci (i j : I) :
    2*ricciChange m.C m.dC i.succ j.succ =
      -m.c*(m.dS 0 i j - square m.S m.b i j) := by
  rw [contracted,m.product,m.product,m.symmetry_square i j,dLower]
  ring

end Slice
end Ricci5.Kummer.Projection.Tensor
