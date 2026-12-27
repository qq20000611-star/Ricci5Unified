import Ricci5.KummerA5Moment

/-! # Integrability and the exact parabolic Jacobian on the lifted space -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {b : ℝ} {F : Field}

def dilate (d : 0 < b) : Y ≃L[ℝ] Y :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := δ b
    invFun := δ (1/b)
    map_add' := δ_add b
    map_smul' := δ_smul b
    left_inv := by intro y; rw [δ_comp,div_mul_cancel₀ _ d.ne']; simp [δ]
    right_inv := by intro y; rw [δ_comp,mul_div_cancel₀ _ d.ne']; simp [δ]
  }

theorem dilate_int (d : 0 < b) (a : Integrable F) :
    Integrable (fun y => F (δ b y)) := (transport₁ (dilate d) a).1

theorem integral_δ (d : 0 < b) (a : Integrable F) :
    (∫ z, F (δ b z)) = (b^7)⁻¹ * ∫ z, F z := by
  have e (t : ℝ) : (∫ y : E, F (δ b (t,y))) = (b^5)⁻¹ * ∫ y : E, F (b^2*t,y) := by
    simpa [δ,E,Ix,smul_eq_mul] using! Measure.integral_comp_smul_of_nonneg volume
      (fun y : E => F (b^2*t,y)) b (hR:=d.le)
  rw [Measure.volume_eq_prod ℝ E,integral_prod _ (dilate_int d a),integral_prod F a]
  simp_rw [e]
  rw [integral_const_mul]
  have v := Measure.integral_comp_smul_of_nonneg volume (fun t : ℝ => ∫ y : E, F (t,y))
    (b^2) (hR:=sq_nonneg _)
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at v
  rw [v]; ring

theorem translated (d : 0 < b) (a : Integrable F) (z : Y) :
    Integrable (fun y => F (z - δ b y)) ∧
      (∫ y, F (z - δ b y)) = (b^7)⁻¹ * ∫ y, F y := by
  have := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure Y)
  have l := a.comp_sub_left z
  exact ⟨dilate_int d l,(integral_δ d l).trans
    (congrArg ((b^7)⁻¹ * ·) (integral_sub_left_eq_self F volume z))⟩

theorem size_sub (z y : Y) (d : 0 < b) : size (z-δ b y) ≤ (size z+b+b^2)*size y := by
  have h : ‖δ b y‖ ≤ (b+b^2)*‖y‖ := by
    rw [Prod.norm_def (δ b y),δ]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg b),norm_smul,abs_of_pos d]
    exact max_le (mul_le_mul (by linarith) (by simpa only [Real.norm_eq_abs] using norm_fst_le y)
      (abs_nonneg _) (by positivity)) (mul_le_mul (by nlinarith) (norm_snd_le y)
      (norm_nonneg _) (by positivity))
  unfold size
  nlinarith [norm_sub_le z (δ b y),norm_nonneg y,mul_nonneg (norm_nonneg z) (norm_nonneg y)]

theorem damp_sample (z y : Y) (d : 0 < b) (F : Field) :
    damp (sample b F z) y ≤ (size z+b+b^2)^7 * damp F (z-δ b y) := by
  rw [damp,damp,sample,←mul_div_assoc,div_le_div_iff₀ (pow_pos (size_pos _) _)
    (pow_pos (size_pos _) _)]
  have h := pow_le_pow_left₀ (size_pos _).le (size_sub z y d) 7
  rw [mul_pow] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

end Ricci5.Kummer.Terminal
