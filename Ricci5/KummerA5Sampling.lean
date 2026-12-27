import Ricci5.KummerA5Dilation

/-! # Damped integrability is stable under sampling and kernel differentiation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {F H : Field} {b : ℝ}

theorem of_bounded (h : Data F) : Tempered F := by
  obtain ⟨M,_,a⟩ := h.bound
  refine ⟨h.meas,?_⟩
  have i : Integrable (fun z : Y => size z ^ (-(7:ℝ))) :=
    integrable_one_add_norm (by simp [Y,E,Ix]; norm_num : (Module.finrank ℝ Y : ℝ) < 7)
  apply (i.const_mul M).mono' (damp_meas h.meas).aestronglyMeasurable
  filter_upwards with y
  simp only [Real.norm_eq_abs,abs_of_nonneg (damp_nn _ _)]
  rw [Real.rpow_neg (size_pos y).le,Real.rpow_ofNat,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (a y) (pow_pos (size_pos _) _).le

namespace Tempered
variable (a : Tempered F)
include a

theorem sample_bound (d : 0 < b) (z : Y) : Tempered (sample b F z) ∧
    total₁ (sample b F z) ≤ (size z+b+b^2)^7 * ((b^7)⁻¹ * total₁ F) := by
  have m : Measurable (sample b F z) := a.meas.comp (continuous_const.sub
    (continuous_δ b)).measurable
  obtain ⟨i,e⟩ := translated d a.int z
  have h := i.const_mul ((size z+b+b^2)^7)
  have l : Integrable (damp (sample b F z)) :=
    h.mono' (damp_meas m).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (damp_nn _ _)]; exact damp_sample _ _ d _)
  refine ⟨⟨m,l⟩,(integral_mono l h (fun y => damp_sample _ y d F)).trans_eq ?_⟩
  rw [integral_const_mul,e,total₁]

theorem sampled (d : 0 < b) (z : Y) : Tempered (sample b F z) := (a.sample_bound d z).1

theorem integrable (h : Rapid H) (m : Measurable H) :
    Integrable (fun z => H z * F z) := by
  obtain ⟨C,_,e⟩ := h 7
  apply (a.int.const_mul C).mono' (m.mul a.meas).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,damp,←mul_div_assoc,le_div_iff₀ (pow_pos (size_pos _) _),
    mul_right_comm]
  exact mul_le_mul_of_nonneg_right (e y) (abs_nonneg _)

theorem packet (k : Kernel H) (d : 0 < b) (z : Y) :
    Integrable (fun y => H y * sample b F z y) :=
  (a.sampled d z).integrable k.zero k.smooth.continuous.measurable

theorem derivative (k : Kernel H) (i : Dir) :
    HasDerivAt (fun t => ∫ y, H (line y (dir i) t) * F y) (∫ y, pd i H y * F y) 0 := by
  obtain ⟨C,_,l⟩ := (k.pd i).zero.shifted 7
  let A := fun t y => H (line y (dir i) t) * F y
  let B := fun t y => pd i H (line y (dir i) t) * F y
  have u : Integrable (A 0) := by
    simpa only [A,line_zero] using! a.integrable k.zero k.smooth.continuous.measurable
  have v : Integrable (B 0) := by
    simpa only [B,line_zero] using! a.integrable (k.pd i).zero (k.pd i).smooth.continuous.measurable
  have r (t) : Measurable (A t) :=
    (k.smooth.continuous.measurable.comp (show Measurable (fun y => line y (dir i) t) by
      unfold line; fun_prop)).mul a.meas
  have x := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=A) (F':=B)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => (r t).aestronglyMeasurable) u v.aestronglyMeasurable
    (Eventually.of_forall fun y t w => show ‖B t y‖ ≤ C * damp F y from by
      have e : ‖t • dir i‖ ≤ 1 := by
        rw [norm_smul,norm_dir,mul_one,Real.norm_eq_abs]
        exact (abs_lt.mpr w).le
      dsimp only [B]
      rw [Real.norm_eq_abs,abs_mul,damp,←mul_div_assoc,le_div_iff₀ (pow_pos (size_pos _) _),
        mul_right_comm]
      exact mul_le_mul_of_nonneg_right (l y _ e) (abs_nonneg _))
    (a.int.const_mul C) (Eventually.of_forall fun y t _ =>
      (pd_diff k.smooth i y t).mul_const (F y))
  simpa only [A,B,line_zero] using! x.2
end Tempered

end Ricci5.Kummer.Terminal
