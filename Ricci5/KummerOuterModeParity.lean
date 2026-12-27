import Ricci5.KummerOuterTerminalMode

/-! # Transverse parity, axial parity and caloric controls for all admissible indices -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

theorem angle_flip (a : ℝ) (i : Ix) (x : ℝ) :
    angle a i (reflectSign i * x) = reflectSign i * angle a i x := by
  by_cases j : i=0 <;> simp [angle,reflectSign,j]

theorem angle_neg (a : ℝ) (i : Ix) (x : ℝ) :
    angle a i (-x) = reflectSign i * angle a i x := by
  by_cases j : i=0 <;> simp [angle,reflectSign,j]

theorem factor_neg (e : s*s = 1) (x : ℝ) : factor s (-x) = s * factor s x := by
  rcases (mul_eq_zero.mp (show (s-1)*(s+1) = 0 by nlinarith)) with p|p
  · simp [factor,show s=1 by linarith]
  norm_num [factor,show s = -1 by linarith]

theorem mode_signed (h : Aligned A) (a : ℝ) (e : s*s = 1) (p : Key n s) :
    Signed s (mode A a s p.val) := by
  have j := p.property.2
  have b : signOf p.val = s := by
    calc
      _ = (s*s)*signOf p.val := by rw [e,one_mul]
      _ = s := by rw [mul_assoc,j,mul_one]
  unfold signOf at b
  unfold Aligned at h
  constructor
  · intro x
    simp only [mode,h,reflect_apply,angle_flip,mul_pow,Finset.prod_mul_distrib,b]
    rw [show reflectSign 0 = 1 by simp [reflectSign],one_mul,mul_left_comm]
  intro x
  simp only [mode,map_neg,PiLp.neg_apply,angle_neg,mul_pow,Finset.prod_mul_distrib,b,
    factor_neg e]
  rw [mul_mul_mul_comm,e,one_mul]

theorem control_exists (h : Aligned A) (T a : ℝ) (e : s*s = 1) (p : Key n s) :
    ∃ F, Wave (periods A) F ∧ Symmetric s F ∧ ∀ x, F (T,x) = mode A a s p.val x :=
  (mode_trig A a s p.val).preserve T h.preserves (periods_neg A) e (mode_signed h a e p)

def control (h : Aligned A) (T a : ℝ) (e : s*s = 1) (p : Key n s) :=
  (control_exists h T a e p).choose

theorem control_spec (h : Aligned A) (T a : ℝ) (e : s*s = 1) (p : Key n s) :
    Wave (periods A) (control h T a e p) ∧ Symmetric s (control h T a e p) ∧
    ∀ x, control h T a e p (T,x) = mode A a s p.val x :=
  (control_exists h T a e p).choose_spec

end Ricci5.Outer
