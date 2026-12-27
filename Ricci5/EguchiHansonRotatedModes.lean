import Ricci5.EulerShellMeasure

/-! Orthonormal rotation of the two Hopf-angle dependent cap modes. Rotating
both arguments preserves the shell mass. Pairing a fixed first direction with
the rotating pair instead loses that direction on a whole circle. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace Quaternion
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.PeriodMoments Ricci5.PeriodMoments.QuaternionFrame

def rotatedMode (ψ : ℝ) (q : ℍ) : Fin 3 → Columns :=
  ![Real.cos ψ • mode 0 q-Real.sin ψ • mode 1 q,
    Real.sin ψ • mode 0 q+Real.cos ψ • mode 1 q,mode 2 q]

private theorem mode_norm (q : ℍ) (j : Fin 3) : ‖mode j q‖^2=4*‖q‖^2 := by
  rw [←real_inner_self_eq_norm_sq,mode_inner,if_pos rfl]

theorem rotatedMode_inner (ψ : ℝ) (q : ℍ) (i j : Fin 3) :
    ⟪rotatedMode ψ q i,rotatedMode ψ q j⟫_ℝ=⟪mode i q,mode j q⟫_ℝ := by
  fin_cases i <;> fin_cases j <;>
    simp (config:={decide:=true}) [rotatedMode,inner_sub_left,inner_sub_right,
      inner_add_left,inner_add_right,mode_norm,norm_sub_sq_real,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,mode_inner] <;>
    nlinarith only [congrArg (fun t => t*‖q‖^2) (Real.sin_sq_add_cos_sq ψ)]

def rotatingEulerMode (a : ℝ) (i : Fin 3) (y : EulerShell) :=
  rotatedMode y.2.2.2 (periodQuaternion a (a*y.1)) i

theorem rotating_shell_gram {a : ℝ} (ha : 0<a) (i j : Fin 3) :
    (∫ y, ⟪rotatingEulerMode a i y,rotatingEulerMode a j y⟫_ℝ ∂scaledVolume a)=
      if i=j then shellMass else 0 := by
  simp only [rotatingEulerMode,rotatedMode_inner]
  exact eulerShell_gram ha i j

/-- The angular average of the mixed pairing, before the positive radial
weight is applied. Exactly one column survives the full Hopf circle. -/
theorem mixed_angular_average (q : ℍ) (i j : Fin 3) :
    (∫ ψ in (0:ℝ)..(2*Real.pi), ⟪mode i q,rotatedMode ψ q j⟫_ℝ)=
      if i=2 ∧ j=2 then (2*Real.pi)*(4*‖q‖^2) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide:=true}) [mode_norm,rotatedMode,inner_sub_right,inner_add_right,real_inner_smul_right,
      mode_inner,intervalIntegral.integral_mul_const,intervalIntegral.integral_neg,
      integral_cos,integral_sin,Real.sin_two_pi,Real.cos_two_pi,smul_eq_mul] <;> ring

end Ricci5.EguchiHanson.PeriodForm
