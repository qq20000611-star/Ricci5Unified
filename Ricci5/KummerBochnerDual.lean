import Ricci5.KummerBochnerTrace

/-! # Dual metric, lowering and the basis of gradients -/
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

open Jet
variable {u v : Ix → Jet a} {B₀ : Square} {C₀ : Row → Square}

open Matrix

def dual (a : Square) : Square := fun i j => ((mat a)⁻¹ : Mat) i j
def invertible (a : Square) : Prop := IsUnit (mat a)
def grads (a D : Square) : Square := fun i => gradient a (D i)

def lower (g : Ix → Ix → Jet a) (p : Row) : Square := raise (dual a) (christ g p)

theorem mat_sym (h : Symm a) : (mat a)ᵀ = mat a := by
  ext i j; exact h j i

theorem inv_ok (h : invertible a) : mat a * mat (dual a) = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)

theorem lowered (g : Ix → Ix → Jet a) (h : invertible a) : Lowered g (lower g) :=
  fun _ => raise_cancel (inv_ok h) _

theorem lower_symm (h : MetricJet g) (p : Row) : Symm (lower g p) := by
  have e : Symm (christ g p) := fun i j => by
    unfold christ; rw [at_symm h p i j,add_comm]
  exact fun i j => swap e _ _

theorem mat_grads (h : Symm a) (D : Square) : mat (grads a D) = mat D * mat a := by
  ext i j
  simp only [mul_apply,mat_apply,grads,gradient]
  exact Finset.sum_congr rfl fun k _ => by rw [h k j,mul_comm]

theorem grad_basis (h : Symm a) (q : invertible a) {D : Square} (d : invertible D) :
    push (dual (raise D a)) (grads a D) = a := by
  have e : mat (push (dual (raise D a)) (grads a D)) = mat a := by
    apply (IsUnit.mul_right_inj d).mp
    rw [mat_push,←mul_assoc,←mul_assoc,mat_grads h,transpose_mul,mat_sym h,
      ←mul_assoc (mat D) (mat a),←mat_raise]
    · have t : invertible (raise D a) := by
        rw [invertible,mat_raise]
        exact (IsUnit.mul d q).mul ((isUnit_transpose _).mpr d)
      rw [inv_ok t,one_mul]
  exact congrArg (fun M : Mat => fun i j => M i j) e

end Ricci5.Bochner
