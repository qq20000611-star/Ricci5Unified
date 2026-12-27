import Ricci5.KummerA1OscillatingJet
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The Frobenius norm is independent of frame normalization -/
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
open scoped Matrix.Norms.Frobenius

theorem frob_trace (B : Matrix N N ℝ) : ‖B‖ = Real.sqrt (B * Bᵀ).trace := by
  simp [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow,Matrix.trace,Matrix.mul_apply,sq]

theorem frob_rotation (B U : Matrix N N ℝ) (o : Uᵀ * U = 1) :
    ‖Uᵀ * B * U‖ = ‖B‖ := by
  have t := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl N)).mp o
  have h (P : Matrix N N ℝ) : U * (Uᵀ * P) = P := by
    rw [←Matrix.mul_assoc,t,Matrix.one_mul]
  rw [frob_trace,frob_trace]
  congr 1
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc,h]
  rw [←Matrix.mul_assoc B Bᵀ,←Matrix.mul_assoc Uᵀ,Matrix.trace_mul_cycle,t,Matrix.one_mul]

theorem frob_bound {B : Matrix N N ℝ} (s : 0 ≤ c) (v : ∀ i j, |B i j| ≤ c) :
    ‖B‖ ≤ 4*c := by
  rw [Matrix.frobenius_norm_def,←Real.sqrt_eq_rpow]
  have n : ∑ i, ∑ j, ‖B i j‖ ^ (2:ℝ) ≤ ∑ _i : N, ∑ _j : N, c^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [Real.rpow_two,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (v _ _) _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,n.trans ?_⟩
  simp only [N,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end Sharp

end Ricci5.Kummer.AxisChart
