import Ricci5.KummerHorizonRead

/-! # Eliminating the angular lift in the radial energy -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Kummer.Forms
open scoped Quaternion InnerProductSpace

omit [FlatShape]

theorem re_flat (q w : C2) : (radialLinear q w).re = ⟪quat q,quat w⟫_ℝ := by
  simp [radialLinear,quat,Quaternion.inner_def,Complex.mul_re]
  ring

theorem im_flat (q w : C2) :
    (radialLinear q w).im = flatForm (imaginary 1 0 0) (quat q) (quat w) := by
  simp [radialLinear,quat,flatForm,imaginary,Quaternion.inner_def,Complex.mul_im]
  ring

def axis (v : Spin) (q w : C2) :=
  flatForm (imaginary (v 0) (v 1) (v 2)) (quat q) (quat w)

theorem rotated_re (h : Band v) (q w : C2) :
    (radialLinear (rotate (star (lift v)) q) (rotate (star (lift v)) w)).re =
      (radialLinear q w).re := by
  rw [re_flat,re_flat,rotate_quat,rotate_quat]
  have d := flatForm_pullback h.star_unit 1 (quat q) (quat w)
  rw [mul_one,Quaternion.star_mul_self,h.star_unit] at d
  simpa [flatForm] using d

theorem rotated_im (h : Band v) (q w : C2) :
    (radialLinear (rotate (star (lift v)) q) (rotate (star (lift v)) w)).im =
      axis v q w / magnitude v := by
  rw [im_flat,rotate_quat,rotate_quat,flatForm_pullback h.star_unit,star_star,lift_carries h.1]
  have m : imaginary (v 0/magnitude v) (v 1/magnitude v) (v 2/magnitude v) =
      (magnitude v)⁻¹ • imaginary (v 0) (v 1) (v 2) := by
    ext <;> simp [imaginary,div_eq_inv_mul]
  rw [m,flatForm,smul_mul_assoc,real_inner_smul_left,←div_eq_inv_mul]
  rfl

end Ricci5.Horizon
