import Ricci5.KummerA2Rapid
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

/-! # Integrable envelopes in the full space-time measure -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

scoped instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure E)).IsAddHaarMeasure
  infer_instance

namespace Rapid
variable {k : Field}

theorem dominant (h : Rapid k) : ∃ D : Field, Integrable D ∧
    ∀ z y, ‖y‖ ≤ 1 → |k (z+y)| ≤ D z := by
  let n := Module.finrank ℝ Y + 1
  have p : (Module.finrank ℝ Y : ℝ) < (n : ℝ) := by norm_num [n]
  obtain ⟨C,_,a⟩ := h.shifted n
  refine ⟨fun z => C * size z ^ (-(n:ℝ)),(integrable_one_add_norm p).const_mul C,
    fun z y hy => ?_⟩
  dsimp only
  rw [Real.rpow_neg (size_pos _).le,Real.rpow_natCast,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (size_pos _) n)).mpr (a z y hy)

theorem integrable (h : Rapid k) (t : Measurable k) : Integrable k := by
  obtain ⟨D,d,a⟩ := h.dominant
  exact d.mono' t.aestronglyMeasurable (Eventually.of_forall fun z => by
    simpa using a z 0 (by simp))

theorem weighted (h : Rapid k) (t : Measurable k) (n : ℕ) :
    Integrable (fun z => |k z| * size z^n) := by
  simpa only [abs_mul,abs_of_pos (pow_pos (size_pos _) _)]
    using ((h.mul_size n).integrable (t.mul (size_cont.measurable.pow_const n))).abs

end Rapid

def mass (K : Field) (n : ℕ) := ∫ z, |K z| * size z^n
theorem mass_nn (K : Field) (n : ℕ) : 0 ≤ mass K n :=
  integral_nonneg fun z => mul_nonneg (abs_nonneg _) (pow_pos (size_pos z) _).le

theorem envelope {f k : Field} (a : Rapid k) (b : Measurable k) (n : ℕ) (M : ℝ)
    (t : ∀ z, |f z| ≤ M * size z ^ n) :
    |∫ z, k z * f z| ≤ M * mass k n := by
  rw [←Real.norm_eq_abs,mass,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((a.weighted b n).const_mul M)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (t z) (abs_nonneg _)

end Ricci5.Kummer.AxisHeat
