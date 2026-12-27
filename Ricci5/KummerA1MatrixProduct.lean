import Ricci5.KummerA1Matrix

/-! # Product rule and regularity in matrix notation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}


def mm (G H : MF ι) : MF ι := fun i j z => ∑ r, G i r z * H r j z

@[simp] theorem mat_mm (G H : MF ι) (z : Y) : mat (mm G H) z = mat G z * mat H z := rfl

omit [Fintype ι] in
theorem SM.tr (s : SM D G) : SM D (trp G) := fun i j => s j i

theorem SM.mm_reg (g : SM D G) (h : SM D H) : SM D (mm G H) :=
  fun i j => smooth_sum Finset.univ (fun r _ => (g i r).mul (h r j))

theorem RM.mul [OpenD D] (g : RM D a k G) (h : RM D a k H) : RM D a k (mm G H) :=
  fun i j => reg_sum (fun r => (g i r).mul (h r j))

theorem SM.deriv (g : SM D G) (h : SM D H) (d : Dir) (p : z ∈ D) :
    mat (MD d (mm G H)) z = mat (MD d G) z * mat H z + mat G z * mat (MD d H) z := by
  apply Matrix.ext
  intro i j
  refine (pd_sum Finset.univ (fun r _ => (g i r).mul (h r j)) d p).trans ?_
  simp only [fun r => (g i r).pmul (h r j) d p,Pi.add_apply,Pi.mul_apply,
    Finset.sum_add_distrib,Matrix.add_apply,Matrix.mul_apply,mat_apply,MD]

omit [Fintype ι] in
theorem RM.congr [OpenD D] (g : RM D a k G) (e : EqOn (mat G) (mat H) D) : RM D a k H :=
  fun i j => (g i j).congr (fun _ l => congrArg (fun B => B i j) (e l))
omit [Fintype ι] in
theorem md_congr [OpenD D] (e : EqOn (mat G) (mat H) D) (d : Dir) (p : z ∈ D) :
    mat (MD d G) z = mat (MD d H) z :=
  Matrix.ext fun i j => pd_congr (F:=G i j) (G:=H i j)
    (fun _ l => congrArg (fun B => B i j) (e l)) d p

variable [DecidableEq ι]

def mi (G : MF ι) : MF ι := matrixField (fun z => (mat G z)⁻¹)
@[simp] theorem mat_mi (G : MF ι) (z : Y) : mat (mi G) z = (mat G z)⁻¹ := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem md_const [OpenD D] {m : Matrix ι ι ℝ}
    (e : EqOn (mat G) (fun _ => m) D) (d : Dir) (p : z ∈ D) :
    mat (MD d G) z = 0 := by
  apply Matrix.ext
  intro i j
  have v : EqOn (G i j) (fun _ => m i j) D := fun _ q => congrArg (fun B => B i j) (e q)
  exact (pd_congr v d p).trans (by rw [pd_constant]; rfl)

end Ricci5.Kummer.AxisChart
