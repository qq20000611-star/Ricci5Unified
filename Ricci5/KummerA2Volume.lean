import Ricci5.KummerA2Partition
import Ricci5.KummerA2Cancellation
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Jacobian of a dyadic parabolic dilation on the flat lift -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

theorem rapid_double {k : Field} (r : Rapid k) : Rapid (fun z => k (δ 2 z)) := by
  intro n
  obtain ⟨C,c,t⟩ := r n
  refine ⟨C,c,fun z => ?_⟩
  have b : size z ≤ size (δ 2 z) := by
    simp only [size,Prod.norm_def,δ,Real.norm_eq_abs,abs_mul,norm_smul]
    apply add_le_add le_rfl
    apply max_le_max
    · rw [abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_nonneg z.1]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [norm_nonneg z.2]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le b _) (abs_nonneg _)).trans
    (t _)

theorem integrate_double {f : Field} (a : Integrable f)
    (b : Integrable (fun z => f (δ 2 z))) :
    4*2^5 * (∫ z, f (δ 2 z)) = ∫ z, f z := by
  have r (s : ℝ) : (∫ y : E, f (δ 2 (s,y))) =
      (2^5 : ℝ)⁻¹ * ∫ y : E, f (4*s,y) := by
    have p := Measure.integral_comp_smul_of_nonneg volume (fun y : E => f (4*s,y)) 2
      (hR:=by norm_num)
    simpa [δ,E,Ix,smul_eq_mul,show (2:ℝ)^2=4 by norm_num] using! p
  have u := integral_prod (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure E)) f a
  have v := integral_prod (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure E))
    (fun z => f (δ 2 z)) b
  change 4*2^5 * (∫ z, f (δ 2 z) ∂(volume : Measure ℝ).prod (volume : Measure E)) =
    ∫ z, f z ∂(volume : Measure ℝ).prod (volume : Measure E)
  rw [v,u]
  simp_rw [r]
  rw [integral_const_mul]
  have t := Measure.integral_comp_smul_of_nonneg volume (fun s : ℝ => ∫ y : E, f (s,y)) 4
    (hR:=by norm_num)
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at t
  rw [t]
  ring

theorem double_packet (b : ℝ) {F : Field} (f : Data F) (z : Y) :
    (4*2^5)*avg b (fun y => R (δ 2 y)) F z = avg (b/2) R F z := by
  have a := bandR.kernel.integrable f (b/2) z
  have t := (f.sample b z).integrable (bandR.smooth.continuous.comp (continuous_δ 2))
    (rapid_double bandR.rapid)
  have e : (fun y => R (δ 2 y) * sample (b/2) F z (δ 2 y)) =
      (fun y => R (δ 2 y) * sample b F z y) := by
    simp only [sample,δ_comp,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have v := integrate_double a (by rw [e]; exact t)
  rw [e] at v
  exact v

end Ricci5.Kummer.AxisHeat
