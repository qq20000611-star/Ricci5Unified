import Ricci5.KummerKatoRefined

/-! # The strict curvature gap transverse to the exceptional harmonic direction -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

def gap (P : Mat4) : ℝ := (P 1 0)^2 + (P 2 0)^2

theorem action_generator (a r : ℝ) (n : Fin 3) :
    curvatureAction a r (generator n) = (-2*eigenvalue a n r) • generator n := by
  rw [curvatureAction_formula]
  simp only [Fin.sum_univ_three,generator_sandwich]
  have e (u : ℝ) (A : Mat4) : u • (-A)=(-u) • A := by rw [smul_neg,neg_smul]
  fin_cases n <;> simp [eigenvalue,Fin.ext_iff,e,←add_smul]
  module

theorem action_quaternion (a r : ℝ) (u : Three) :
    curvatureAction a r (quaternionMatrix u) =
      quaternionMatrix (fun n => -2*eigenvalue a n r*u n) := by
  rw [quaternion_sum,quaternion_sum,curvatureAction_formula]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_smul,← action_generator,curvatureAction_formula,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm]

theorem curvature_gap {P : Mat4} (h : LeftForm P) (r : ℝ) :
    2*contract P (curvatureAction 1 r P) =
      (16/r^6)*contract P P - (96/r^6)*gap P := by
  obtain ⟨u,rfl⟩ := h
  rw [action_quaternion,entry_pair,entry_pair]
  norm_num [dotProduct,Fin.sum_univ_three,eigenvalue,radialEigenvalue,gap,quaternionMatrix]
  ring

theorem gap_nonneg (P : Mat4) : 0 ≤ gap P := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gap_zero {P : Mat4} (h : LeftForm P) (p : gap P = 0) :
    P = P 3 0 • generator 2 := by
  obtain ⟨u,rfl⟩ := h
  have b : u 0 ^ 2 + u 1 ^ 2 = 0 := p
  have l : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
  have m : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
  rw [quaternion_sum,Fin.sum_univ_three,l,m,zero_smul,zero_smul,add_zero,zero_add]
  simp [generator,quaternionMatrix]

end Ricci5.Kato
