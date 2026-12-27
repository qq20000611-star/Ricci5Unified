import Ricci5.KummerPencilRead

/-! # Second derivative of a varying continuous linear map applied to an affine argument -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : E → X →L[ℝ] Y} {A : E → X} {k : E →L[ℝ] X} {y : E}

theorem differentiable_near {f : E → W} (a : ContDiffAt ℝ ∞ f y) :
    ∀ᶠ p in 𝓝 y, DifferentiableAt ℝ f p :=
  ((a.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ e => e.differentiableAt (by simp)

theorem fixed (d : DifferentiableAt ℝ F y) (x : X) (p : E) :
    fderiv ℝ (fun z => F z x) y p = fderiv ℝ F y p x := by
  rw [fderiv_clm_apply d (differentiableAt_const _)]
  simp

theorem mixed_apply (h : ContDiffAt ℝ ∞ F y) (b : ContDiffAt ℝ ∞ A y) (d : ∀ q, HasFDerivAt A k q) (r s : E) :
    fderiv ℝ (fderiv ℝ (fun z => F z (A z))) y r s =
      fderiv ℝ F y r (k s) + (fderiv ℝ F y s (k r) + fderiv ℝ (fderiv ℝ F) y r s (A y)) := by
  have e := h.differentiableAt (by simp)
  have m := (h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have n : DifferentiableAt ℝ (fun z => fderiv ℝ F z s) y :=
    m.clm_apply (differentiableAt_const _)
  have l := ((h.clm_apply b).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have a : (fun z => fderiv ℝ (fun z => F z (A z)) z s) =ᶠ[𝓝 y]
      (fun z => F z (k s) + fderiv ℝ F z s (A z)) := by
    filter_upwards [differentiable_near h] with z b
    rw [fderiv_clm_apply b (d z).differentiableAt,(d z).fderiv]
    rfl
  rw [←fixed l s r,a.fderiv_eq,fderiv_fun_add (e.clm_apply (differentiableAt_const _))
    (n.clm_apply (d y).differentiableAt),add_apply,fixed e,fderiv_clm_apply n
    (d y).differentiableAt,(d y).fderiv,add_apply,ContinuousLinearMap.flip_apply,fixed m]
  rfl

end Ricci5.Pencil
