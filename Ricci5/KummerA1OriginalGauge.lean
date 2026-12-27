import Ricci5.KummerA1ShortLifetime

/-! # Smoothness of the actual velocity field of any smooth local chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

theorem product_smooth {ι : Type} {f : ι → Scalar} (s : Finset ι) (b : ∀ i, Smooth D (f i)) :
    Smooth D (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Smooth.const D 1
  | @insert i s e h =>
    simp only [Finset.prod_insert e]
    exact (b i).mul h

theorem det_smooth {ι : Type} [Fintype ι] [DecidableEq ι] {f : Y → Matrix ι ι ℝ}
    (b : ∀ i j, Smooth D (fun z => f z i j)) : Smooth D (fun z => (f z).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact smooth_sum Finset.univ (fun σ _ => (Smooth.const D _).mul
    (product_smooth _ (fun j => b (σ j) j)))

theorem inverse_smooth (h : SM D G)
    (v : ∀ z ∈ D, mat G z * (mat G z)⁻¹ = 1) : SM D (mi G) := by
  intro i j
  have m := det_smooth (f:=mat G) h
  have t := det_smooth (D:=D)
    (f:=fun z => (mat G z).submatrix j.succAbove i.succAbove)
    (fun k l => h (j.succAbove k) (i.succAbove l))
  change Smooth D (fun y => (mat G y)⁻¹ i j)
  have u (y : Y) := Matrix.adjugate_fin_succ_eq_det_submatrix (n:=4) (mat G y) i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    u]
  exact fun z e => ((m z e).inv (Matrix.det_ne_zero_of_right_inverse (v z e))).mul
    (contDiffAt_const.mul (t z e))

def FullRank (D : Set Y) (φ : Position) :=
  ∀ z ∈ D, mat (jac φ) z * (mat (jac φ) z)⁻¹ = 1

theorem velocity_smooth (h : smoothMap D φ) (l : FullRank D φ) (i : Ix) :
    Smooth D (gauge φ i) := by
  have s : SM D (jac φ) := fun b c => (h.part b).partial (some c)
  exact smooth_sum Finset.univ (fun j _ => (inverse_smooth s l i j).mul ((h.part j).partial none))

end Sharp

end Ricci5.Kummer.AxisChart
