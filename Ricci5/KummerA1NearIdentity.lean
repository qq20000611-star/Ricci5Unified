import Ricci5.KummerA1PulledParity

/-! # A quantitative lower bound close to the Euclidean metric -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem euclidean_form (x : Ix → ℝ) :
    form (1 : Matrix Ix Ix ℝ) x x = ∑ i, x i ^ 2 := by
  simp [form,dotProduct,sq]

theorem form_difference (g h : Matrix Ix Ix ℝ) (x : Ix → ℝ) :
    form (g-h) x x = form g x x - form h x x := by
  rw [form,form,form,Matrix.sub_mulVec,dotProduct_sub]

theorem entry_bound_form (g : Matrix Ix Ix ℝ) (x : Ix → ℝ)
    (b : ∀ i j, |g i j| ≤ 1/10) :
    |form g x x| ≤ 1/2 * (∑ i, x i^2) := by
  rw [form_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i : Ix, ∑ j : Ix, (x i ^ 2 + x j ^ 2)/20)
  · refine Finset.sum_le_sum fun i _ => ?_
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_mul]
    have r := mul_le_mul_of_nonneg_left (b i j) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    nlinarith [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
  simp only [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.mul_sum,show Fintype.card Ix = 5 from rfl]
  norm_num
  linarith

theorem elliptic_near_identity (g : Matrix Ix Ix ℝ)
    (b : ∀ i j, |g i j - (1 : Matrix Ix Ix ℝ) i j| ≤ 1/10) : lowerBound g (1/2) := by
  intro v
  have r := entry_bound_form (g-1) v b
  rw [form_difference,euclidean_form,abs_le] at r
  linarith

end Ricci5.Kummer.AxisChart
