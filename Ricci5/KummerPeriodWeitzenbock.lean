import Ricci5.KummerPeriodCurvature

/-! Ricci-flat commutator and Weitzenböck formula.
F i j k l is (∇ᵢ∇ⱼ B)ₖₗ in a normal orthonormal frame.
The pointwise assumptions here are the curvature symmetries,
vanishing Ricci contraction and the covariant commutator law.
No elliptic solvability is assumed or concluded. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

structure FlatRicci (R : Curv) : Prop where
  sym : pairSymm R
  skew : ∀ i j k l, R j i k l= -R i j k l
  ric : ∀ i j, ∑ k, R k i k j=0

def covariant (R : Curv) (B : Mat4) (F : Curv) : Prop :=
  ∀ i j k l, F i j k l - F j i k l =
    -∑ p, (R p k i j * B p l + R p l i j * B k p)

def mixed (F : Curv) : Mat4 := fun i j => ∑ k, (F k i k j - F i k k j)

variable {R F : Curv} {B : Mat4}

theorem mixed_eq (r : FlatRicci R) (c : covariant R B F) :
    mixed F= -curvature R B := by
  ext i j
  have s (k p : Fin 4) : R p j k i=R i k j p := by
    rw [r.skew j p,r.sym j p,r.skew i k,neg_neg]
  unfold covariant at c
  simp only [mixed,c,Matrix.neg_apply,curvature,Finset.sum_add_distrib,s,neg_add_rev]
  have z : (∑ k, -∑ p, R p k k i * B p j)=0 := by
    rw [Finset.sum_neg_distrib,Finset.sum_comm]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro p _
    rw [← Finset.sum_mul]
    have e : (∑ k, R p k k i)=0 := by
      rw [Finset.sum_congr rfl (fun k _ => r.skew k p k i),Finset.sum_neg_distrib,r.ric,neg_zero]
    rw [e,zero_mul]
  rw [z,add_zero,Finset.sum_neg_distrib]

def exteriorLap (F : Curv) : Mat4 := fun i j =>
  ∑ k, (-F i k k j+F j k k i-(F k k i j+F k i j k+F k j k i))

theorem exterior_expand (a : ∀ i j, (F i j)ᵀ= -F i j) :
    exteriorLap F= -(∑ i, F i i) + mixed F - (mixed F)ᵀ := by
  ext i j
  simp only [exteriorLap,mixed,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,
    Matrix.transpose_apply,Matrix.sum_apply,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [skew_entry (a k i) k j]; ring

theorem curvature_neg (R : Curv) (B : Mat4) : curvature R (-B)= -curvature R B := by
  ext i j
  simp [curvature,Finset.sum_neg_distrib]

theorem weitzenbock (r : FlatRicci R) (c : covariant R B F)
    (b : Bᵀ= -B) (a : ∀ i j, (F i j)ᵀ= -F i j) :
    exteriorLap F=lap R B (fun i => F i i) := by
  rw [exterior_expand a,mixed_eq r c,transpose_neg,transpose_curvature r.sym,b,
    curvature_neg,neg_neg,lap,two_smul]
  abel

theorem harmonic_test_kernel {A : Mat4} (r : FlatRicci R) (c : covariant R B F)
    (b : Bᵀ= -B) (a : ∀ i j, (F i j)ᵀ= -F i j)
    (p : ∀ j l, R j l * A = A * R j l) (h : exteriorLap F=0) :
    lap R (J A B) (fun i => J A (F i i))=0 :=
  kernel_J r.sym p ((weitzenbock r c b a).symm.trans h)

end Ricci5.PeriodMoments.PeriodForm
