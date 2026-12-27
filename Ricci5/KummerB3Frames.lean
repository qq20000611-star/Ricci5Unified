import Ricci5.KummerB3Phase
import Ricci5.KummerPeriodClosedTest

/-!
# From a fixed comparison frame to an orthonormal frame

Columns of E are the new frame vectors in the old coordinates.
No derivative of E in the axial variables is used.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

def pull (E h : Mat) := Eᵀ*h*E

theorem pull_sub (E a b) : pull E (a-b) = pull E a - pull E b := by
  rw [pull,Matrix.mul_sub,Matrix.sub_mul]; rfl

theorem pull_add (E a b) : pull E (a+b) = pull E a + pull E b := by
  rw [pull,Matrix.mul_add,Matrix.add_mul]; rfl

theorem pull_smul (E : Mat) (r : ℝ) (a : Mat) : pull E (r • a) = r • pull E a := by
  rw [pull,Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem pull_square {b E : Mat} (e : E*Eᵀ=b) (u : Mat) :
    pull E (square u b) = pull E u * pull E u := by
  rw [← e]
  simp only [square,pull,Matrix.mul_assoc]

theorem pull_pair {b E : Mat} (e : E*Eᵀ=b) (u Z : Mat) :
    contract u (dualize b Z) = tensorPair (pull E u) (pull E Z) := by
  change tensorPair u (b*Z*b) = _
  rw [as_trace,as_trace,← e]
  simp only [pull,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Eᵀ]
  simp only [Matrix.mul_assoc]

theorem pull_apply (E h : Mat) (i j : I) :
    pull E h i j = ∑ k, ∑ l, E k i*E l j*h k l := by
  simp only [pull,mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def four (E : Mat) (F : Second I) : Second I := fun i j =>
   ∑ k, ∑ l, (E k i * E l j) • pull E (F k l)

theorem four_apply (E : Mat) (F : Second I) (a b c d : I) :
    four E F a b c d = ∑ i, ∑ j, ∑ k, ∑ l, (E i a * E j b)*(E k c * E l d)*F i j k l := by
  simp only [four,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pull_apply,
    Finset.mul_sum,mul_assoc]

def cyclic (F : Second I) : Second I := fun a b c d => F b c d a
def flipFirst (F : Second I) : Second I := fun a b => F b a

theorem four_flip (E : Mat) (F : Second I) : four E (flipFirst F) = flipFirst (four E F) := by
  funext a b
  unfold four flipFirst
  rw [Finset.sum_comm]
  simp only [mul_comm (E _ a) (E _ b)]

theorem four_cyclic (E : Mat) (F : Second I) : four E (cyclic F) = cyclic (four E F) := by
  funext a b
  ext c d
  change four E (cyclic F) a b c d = four E F b c d a
  rw [four_apply,four_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  unfold cyclic
  ring

theorem four_add (E : Mat) (F G : Second I) : four E (F+G) = four E F + four E G := by
  funext i j
  simp only [four,Pi.add_apply,pull_add,smul_add,Finset.sum_add_distrib]
theorem four_sub (E : Mat) (F G : Second I) : four E (F-G) = four E F - four E G := by
  funext i j
  simp only [four,Pi.sub_apply,pull_sub,smul_sub,Finset.sum_sub_distrib]
theorem four_smul (E : Mat) (c : ℝ) (F : Second I) : four E (c • F) = c • four E F := by
  funext i j
  simp only [four,Pi.smul_apply,pull_smul,Finset.smul_sum,smul_comm c]

def trFour (b : Mat) (F : Second I) : Mat := ∑ k, ∑ l, b k l • F k l

theorem pull_trFour {E b : Mat} (e : E*Eᵀ=b) (F : Second I) :
    pull E (trFour b F) = trFour 1 (four E F) := by
  rw [← e]
  have h (k : I) : (∑ l, (1:Mat) k l • four E F k l) = four E F k k := by
    simp [Matrix.one_apply]
  unfold trFour
  simp_rw [h]
  simp only [pull,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_smul,four]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

end Ricci5.Kummer.Projection.Tensor
