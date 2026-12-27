import Ricci5.KummerPeriodDivergence

/-! Intertwining in a normal orthonormal frame, Appendix B3.
The algebra uses curvature-pair symmetry and commutation with
the parallel form. Q i is the repeated covariant derivative
∇ᵢ∇ᵢB at the centre, with no summation in its definition. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

abbrev Curv := Fin 4 → Fin 4 → Mat4

def pairSymm (R : Curv) : Prop := ∀ i k j l, R i k j l = R j l i k

def curvature (R : Curv) (H : Mat4) : Mat4 :=
  fun i j => ∑ k, ∑ l, R i k j l * H k l

variable {R : Curv} {A : Mat4}

theorem transpose_curvature (s : pairSymm R) (H : Mat4) :
    (curvature R H)ᵀ = curvature R Hᵀ := by
  ext i j
  simp only [curvature,transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [s j k i l]

theorem by_columns (s : pairSymm R) (H : Mat4) (i j : Fin 4) :
    curvature R H i j = ∑ l, (R j l * H) i l := by
  simp only [curvature,Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [s i k j l]

theorem curvature_left (s : pairSymm R) (c : ∀ j l, R j l * A = A * R j l)
    (H : Mat4) : curvature R (A*H) = A * curvature R H := by
  ext i j
  rw [by_columns s,Matrix.mul_apply]
  simp only [← Matrix.mul_assoc,c]
  simp only [Matrix.mul_assoc]
  conv_lhs => arg 2; ext l; rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [by_columns s,Finset.mul_sum]

theorem curvature_J (s : pairSymm R) (c : ∀ j l, R j l * A = A * R j l)
    (B : Mat4) : curvature R (J A B) = J A (curvature R B) := by
  rw [J,curvature_left s c,← transpose_curvature s,J]

def lap (R : Curv) (H : Mat4) (Q : Fin 4 → Mat4) :=
  -(∑ i, Q i) - (2:ℝ) • curvature R H

theorem lap_J (s : pairSymm R) (c : ∀ j l, R j l * A = A * R j l)
    (B : Mat4) (Q : Fin 4 → Mat4) :
    lap R (J A B) (fun i => J A (Q i)) = J A (lap R B Q) := by
  rw [lap,curvature_J s c,lap]
  simp only [J,transpose_sub,transpose_neg,transpose_sum,transpose_smul,
    Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_sum,Matrix.mul_smul]

theorem kernel_J (s : pairSymm R) (c : ∀ j l, R j l * A = A * R j l)
    {B : Mat4} {Q : Fin 4 → Mat4} (b : lap R B Q=0) :
    lap R (J A B) (fun i => J A (Q i))=0 := by
  rw [lap_J s c,b,J,transpose_zero,Matrix.mul_zero]

end Ricci5.PeriodMoments.PeriodForm
