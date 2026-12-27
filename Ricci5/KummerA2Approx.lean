import Ricci5.KummerA2Steps

/-! # Convergence of the edge averages at every positive time, including the final time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F : Field} {T M : ℝ} {z : Y}

theorem integrable_R : Integrable R :=
  bandR.rapid.integrable bandR.smooth.continuous.measurable

theorem approx_bound (h : ∀ z, |F z| ≤ M) (b : ℝ) (z : Y) :
    |approx b F z| ≤ M := by
  rw [approx,abs_div,abs_of_pos mass_pos,div_le_iff₀ mass_pos,mul_comm]
  have c := norm_integral_le_of_norm_le (μ:=volume)
    (f:=fun y => R y * sample b F z y) (integrable_R.mul_const M)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (edge_nn _)]
      exact mul_le_mul_of_nonneg_left (h _) (edge_nn _))
  rw [Real.norm_eq_abs,integral_mul_const] at c
  exact c

theorem sample_lim (B : ℝ) (t : z ∈ slab T) (p : 0 < z.1) {y : Y} (r : 0 < y.1)
    (c : ContinuousWithinAt F (slab T) z) :
    Tendsto (fun n => sample (scale B n) F z y) atTop (𝓝 (F z)) := by
  have d : Continuous (fun b => z - δ b y) := by unfold δ; fun_prop
  have e : Tendsto (fun n => z - δ (scale B n) y) atTop (𝓝 z) := by
    have a : δ 0 y = 0 := by ext <;> simp [δ]
    simpa only [Function.comp_def,a,sub_zero] using! (d.tendsto 0).comp (scale_lim B)
  apply c.tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨e,?_⟩
  filter_upwards [((continuous_fst.tendsto z).comp e).eventually (Ioi_mem_nhds p)] with n a
  exact ⟨le_of_lt a,(sub_le_self z.1 (mul_nonneg (sq_nonneg _) r.le)).trans t.2⟩

theorem approx_lim (B : ℝ) (t : z ∈ slab T) (p : 0 < z.1)
    (f : Data F) (c : ContinuousWithinAt F (slab T) z) :
    Tendsto (fun n => approx (scale B n) F z) atTop (𝓝 (F z)) := by
  obtain ⟨M,_,h⟩ := f.bound
  have j := tendsto_integral_of_dominated_convergence (μ:=volume)
    (F:=fun n y => R y * sample (scale B n) F z y)
    (f:=fun y => R y * F z) (fun y => R y * M)
    (fun n => (bandR.kernel.integrable f (scale B n) z).aestronglyMeasurable)
    (integrable_R.mul_const M) (fun n => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (edge_nn _)]
      exact mul_le_mul_of_nonneg_left (h _) (edge_nn _))
    (Eventually.of_forall fun y => by
      by_cases g : 0 < y.1
      · exact (sample_lim B t p g c).const_mul _
      rw [edge_support (.inl (le_trans (not_lt.mp g) zero_le_one))]
      simp)
  rw [integral_mul_const] at j
  have q : (∫ y, R y) * F z / μ₀ = F z := by
    change μ₀ * _ / μ₀ = _
    have := mass_pos
    field_simp
  simpa only [q] using! j.div_const μ₀

end Ricci5.Kummer.AxisHeat
