import Ricci5.KummerSpatialRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A constant multiple on an open chart rescales the two derivative
bounds by its absolute value. The target is allowed to have a different
total extension outside that chart. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder

theorem DerivativeBound.scale_transfer {f g : E → ℝ} {o : E} {s α C t T : ℝ}
    (h : DerivativeBound f o s α C) (le : |t| ≤ T)
    (eq : ∀ x ∈ closedBall o s, g =ᶠ[𝓝 x] (t • f)) :
    DerivativeBound g o s α (T*C) := by
  have b : DerivativeBound (t • f) o s α (|t| * C) := by
    refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,fun x hx => (h.diff x hx).const_smul _,?_,?_⟩
    · intro x hx
      rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h.sup x hx) (abs_nonneg _)
    · intro x hx y hy
      rw [fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,
        Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.osc x hx y hy) (abs_nonneg _)
  exact b.transfer le_rfl (mul_le_mul_of_nonneg_right le h.nonneg) eq

end Ricci5.Kummer.Spatial
