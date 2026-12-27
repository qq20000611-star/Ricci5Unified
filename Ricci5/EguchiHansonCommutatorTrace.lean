import Ricci5.EguchiHansonTensorCurvature

/-! Trace of the curvature commutator in the actual adapted frame.
The contraction on the input index vanishes by Ricci flatness. -/
noncomputable section
open Matrix
namespace Ricci5.EguchiHanson.AngularForms

def Rframe (a r : ℝ) (i j : Fin 4) : Mat4 :=
  adaptedCurvature a r (Pi.single i 1) (Pi.single j 1)

theorem trace_curvatureAction (a r : ℝ) (H : Mat4) (k i : Fin 4) :
    ∑ j, (Rframe a r i j*H) k j=curvatureAction a r H k i := by
  simp only [Rframe,Matrix.mul_apply,curvatureAction,Matrix.of_apply]
  exact Finset.sum_comm

theorem curvatureAction_one (a r : ℝ) : curvatureAction a r 1=0 := by
  rw [curvatureAction_formula]
  simp only [Matrix.mul_one,generator_square,smul_neg,←Finset.sum_smul,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_three]
  have e : eigenvalue a 0 r+eigenvalue a 1 r+eigenvalue a 2 r=0 := by simp [eigenvalue]; ring
  rw [e,zero_smul,neg_zero]

theorem ricci_contraction (a r : ℝ) (i k : Fin 4) : ∑ j, Rframe a r i j k j=0 := by
  simpa only [Matrix.mul_one,curvatureAction_one,Matrix.zero_apply] using trace_curvatureAction a r 1 k i

theorem commutator_contraction (a r : ℝ) (H : Mat4) (k i : Fin 4) :
    ∑ j, (Rframe a r i j*H-H*Rframe a r i j) k j=curvatureAction a r H k i := by
  simp only [Matrix.sub_apply,Finset.sum_sub_distrib,trace_curvatureAction]
  have zero : (∑ j, (H*Rframe a r i j) k j)=0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,ricci_contraction,mul_zero,Finset.sum_const_zero]
  rw [zero,sub_zero]

def colDot (P H : Mat4) (i j : Fin 4) := ∑ k, P k i*H k j
def contract (P H : Mat4) := ∑ i,colDot P H i i

abbrev SecondJet := Fin 4 → Fin 4 → Mat4

def RicciIdentity (a r : ℝ) (H : Mat4) (B : SecondJet) :=
  ∀ i j, B i j-B j i=Rframe a r i j*H-H*Rframe a r i j

theorem exchanged_trace {a r : ℝ} {H : Mat4} {B : SecondJet} (h : RicciIdentity a r H B)
    (P : Mat4) :
    (∑ i, ∑ j, colDot P (B i j) i j)-(∑ i, ∑ j, colDot P (B i j) j i)=
      contract P (curvatureAction a r H) := by
  rw [Finset.sum_comm (f:=fun i j => colDot P (B i j) j i),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [colDot]
  rw [Finset.sum_comm (f:=fun j k => P k i*B i j k j),Finset.sum_comm (f:=fun j k => P k i*B j i k j),
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e (j) : B i j k j-B j i k j=(Rframe a r i j*H-H*Rframe a r i j) k j :=
    congrArg (fun T : Mat4 => T k j) (h i j)
  rw [←Finset.mul_sum,←Finset.mul_sum,←mul_sub,←Finset.sum_sub_distrib]
  simp_rw [e,commutator_contraction]

end Ricci5.EguchiHanson.AngularForms
