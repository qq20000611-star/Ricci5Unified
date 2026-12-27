import Ricci5.KummerA1TimePower

/-! # The skew generator in the parallel transport equation -/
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

def wheel : Matrix N N ℝ := Matrix.of fun i j =>
  (if i=0 ∧ j=1 then 1 else 0) - (if j=0 ∧ i=1 then 1 else 0)

theorem wheel_skew : wheelᵀ = -wheel := by
  ext i j
  simp [wheel]

theorem wheel_ne : wheel ≠ 0 := by
  intro h
  have m := congrArg (fun M => M (0:N) (1:N)) h
  norm_num [wheel] at m

def angular (a ε : ℝ) : MF N := fun i j z => spin a ε z * wheel i j

theorem angular_smooth (a ε : ℝ) : SM past (angular a ε) :=
  fun i j => (spin_smooth a ε).mul (Smooth.const _ (wheel i j))

theorem angular_mat (a ε : ℝ) (z : Y) : mat (angular a ε) z = spin a ε z • wheel := rfl

theorem angular_deriv (a ε : ℝ) (i : Dir) (e : z ∈ past) :
    mat (MD i (angular a ε)) z = pd i (spin a ε) z • wheel := by
  ext b c
  have t := (spin_smooth a ε).pmul (Smooth.const _ (wheel b c)) i e
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,pd_constant,mul_zero,add_zero] at t
  exact t

theorem angular_skew (a ε : ℝ) (z : Y) : (mat (angular a ε) z)ᵀ = -(mat (angular a ε) z) := by
  rw [angular_mat,Matrix.transpose_smul,wheel_skew,smul_neg]

def skewMetric (a ε : ℝ) := shear (cross ε (skewFactor a) 1)
def slopeMetric (a ε : ℝ) := shear (cross ε (slopeFactor a) 0)

theorem skew_exists (p : Fraction a) :
    ∃ ε, 0 < ε ∧ Invariant unitCyl a 3 (skewMetric a ε) :=
  shear_small (skew_reg p) (odd_field skew_even 1)

theorem slope_exists (p : Fraction a) :
    ∃ ε, 0 < ε ∧ Invariant unitCyl a 3 (slopeMetric a ε) :=
  shear_small (slope_reg p) (odd_field slope_even 0)

end Sharp

end Ricci5.Kummer.AxisChart
