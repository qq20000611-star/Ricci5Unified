import Ricci5.KummerBochnerDerivative

/-! # Invariance of the Hessian contraction under a change of basis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Matrix
abbrev Mat := Matrix Ix Ix ℝ

def mat (D : Square) : Mat := Matrix.of D

@[simp] theorem mat_apply (D : Square) (i j : Ix) : mat D i j = D i j := rfl

theorem mat_raise (a D : Square) :
    mat (raise a D) = mat a * mat D * (mat a)ᵀ := by
  ext i j
  simp only [mul_apply,transpose_apply,mat_apply,raise,form,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mat_push (a D : Square) :
    mat (push a D) = (mat D)ᵀ * mat a * mat D := by
  ext i j
  simp only [mul_apply,transpose_apply,mat_apply,push,form,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mat_pair (a D : Square) :
    tracePair a D = ((mat a)ᵀ * mat D).trace := by
  simp only [trace,diag_apply,mul_apply,transpose_apply,mat_apply,tracePair]
  rw [Finset.sum_comm]

theorem mat_inner (a D B : Square) :
    inner a D B = ((mat D)ᵀ * (mat a * mat B * (mat a)ᵀ)).trace := by
  rw [inner,mat_pair,mat_raise]

theorem inner_frame (b r D E : Square) :
    inner b (raise r D) (raise r E) = inner (push b r) D E := by
  rw [mat_inner,mat_inner,mat_raise,mat_raise,mat_push]
  simp only [transpose_mul,transpose_transpose,mul_assoc]
  rw [trace_mul_comm (mat r)]
  simp only [mul_assoc]

theorem raise_cancel {a b : Square} (h : mat a * mat b = 1) (D : Square) :
    raise a (raise b D) = D := by
  have e : mat (raise a (raise b D)) = mat D := by
    rw [mat_raise,mat_raise,←mul_assoc (mat a),←mul_assoc (mat a),h,one_mul,
      mul_assoc,←transpose_mul,h,transpose_one,mul_one]
  exact congrArg (fun M : Mat => fun i j => M i j) e

end Ricci5.Bochner
