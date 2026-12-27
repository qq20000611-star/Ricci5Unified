import Ricci5.KummerB4Algebra

/-! # Normalizing perturbations, including weights that vanish -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

def scaleBy (w : I → ℝ) (f : Points I → E) := fun x => w x.1 • f x
def unitPart (w : I → ℝ) (f : Points I → E) := scaleBy w⁻¹ f

namespace H
variable (h : H d w f)
include h
omit [NormedSpace ℝ E] in
theorem vanish (x : Points I) (z : w x.1 = 0) : f x = 0 := by
  have e := h.val x
  simpa [z] using e

theorem scale (hu : ∀ i, 0 ≤ u i) : H d (u*w) (scaleBy u f) := by
  refine ⟨h.cost,h.one,fun x => ?_,fun i => ?_⟩
  · rw [scaleBy,norm_smul,Real.norm_of_nonneg (hu _),Pi.mul_apply,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.val x) (hu _)
  · change ‖u i • f (i,true) - u i • f (i,false)‖ ≤ _
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (hu _),Pi.mul_apply,
      mul_left_comm h.cost, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.diff i) (hu _)

theorem normalize : H d 1 (unitPart w f) := by
  apply (h.scale (u:=w⁻¹) fun i => inv_nonneg.mpr (h.nonneg i)).mono
  intro i
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.one_apply]
  by_cases z : w i = 0
  · simp [z]
  rw [inv_mul_cancel₀ z]

theorem recover (x : Points I) : w x.1 • unitPart w f x = f x := by
  by_cases z : w x.1 = 0
  · rw [z,zero_smul,h.vanish x z]
  exact smul_inv_smul₀ z _

theorem scale_to (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    H d (u*w) (fun x => u x.1 • f x) := h.scale hu

end H

end Ricci5.Kummer.Residual
