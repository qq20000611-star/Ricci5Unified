import Ricci5.KummerA5Tiles

/-! # A uniform L¹ cost for all copies of the fundamental interval -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {p : Params} {f : Fn}

theorem flat_nn (p : Params) (f : Fn) (x) : 0 ≤ flat p f x := by unfold flat; positivity
theorem mass₁_nn (p : Params) (f : Fn) : 0 ≤ mass₁ p f := integral_nonneg fun _ => abs_nonneg _
theorem Data₁.flat_meas (a : Data₁ p f) : Measurable (flat p f) := by
  unfold flat
  have b := a.meas.indicator p.meas
  simp only [←Real.norm_eq_abs]
  exact b.norm.div (measurable_const.add measurable_snd.norm |>.pow_const 2)

theorem Data₁.slice_int (a : Data₁ p f) : Integrable (slice p f) := by
  unfold slice
  apply (integrable_indicator_iff (cell_meas _)).mpr
  exact Integrable.abs a.int

theorem Data₁.piece_int (a : Data₁ p f) (k : ℤ) : IntegrableOn (flat p f) (tile k) := by
  apply Integrable.mono' (((a.slice_int.comp_sub_right (offset k)).const_mul
    (pay k)).integrableOn) a.flat_meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (tile_meas k)] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (flat_nn _ _ _)]
  exact a.major hx

theorem Data₁.piece_pay (a : Data₁ p f) (k : ℤ) :
    ∫ x in tile k, flat p f x ≤ pay k * mass₁ p f := by
  have b := (a.slice_int.comp_sub_right (offset k)).const_mul (pay k)
  apply (setIntegral_mono_on (a.piece_int k) b.integrableOn (tile_meas _) (fun _ j =>
    a.major j)).trans
  apply (setIntegral_le_integral b (Eventually.of_forall (fun x => mul_nonneg
    (pay_nonneg _) (indicator_nonneg (fun _ _ => abs_nonneg _) _)))).trans_eq
  rw [integral_const_mul,integral_sub_right_eq_self,slice,integral_indicator (cell_meas p)]
  rfl

def tileCost := ∑' k, pay k
theorem tileCost_nn : 0 ≤ tileCost := tsum_nonneg pay_nonneg

theorem Data₁.flat_bound (a : Data₁ p f) :
    Integrable (flat p f) ∧ (∫ x, flat p f x) ≤ tileCost * mass₁ p f := by
  have t := pay_sum.mul_right (mass₁ p f)
  have s := Summable.of_nonneg_of_le (fun k => integral_nonneg (μ:=
    (volume : Measure Point).restrict (tile k)) (flat_nn p f)) a.piece_pay t
  have i := integrableOn_iUnion_of_summable_integral_norm a.piece_int (by
    simp only [Real.norm_eq_abs,abs_of_nonneg (flat_nn _ _ _)]; exact s)
  have g := integral_iUnion tile_meas tile_disj i
  rw [tile_full,integrableOn_univ] at i
  rw [tile_full,setIntegral_univ] at g
  refine ⟨i,g.trans_le ?_⟩
  exact (s.tsum_le_tsum a.piece_pay t).trans_eq (tsum_mul_right)

end Ricci5.Kummer.Terminal
