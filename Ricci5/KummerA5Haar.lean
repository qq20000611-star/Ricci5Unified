import Ricci5.KummerA5Tiling
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Change of variables for L¹ data on the lift -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

section
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasureSpace G] [BorelSpace G] [MeasureSpace H] [BorelSpace H]
  [(volume : Measure G).IsAddHaarMeasure] [(volume : Measure H).IsAddHaarMeasure]

def jac (D : G ≃L[ℝ] H) : ℝ :=
  letI := D.isAddHaarMeasure_map volume
  (Measure.addHaarScalarFactor (volume.map D) volume : ℝ)

omit [FiniteDimensional ℝ H] in
theorem jac_nn (D : G ≃L[ℝ] H) : 0 ≤ jac D := by unfold jac; exact_mod_cast NNReal.coe_nonneg _

theorem transport₁ (D : G ≃L[ℝ] H) {u : H → ℝ} (a : Integrable u) :
    Integrable (fun x => u (D x)) ∧ (∫ x, u (D x)) = jac D * ∫ x, u x := by
  have := D.isAddHaarMeasure_map volume
  have m := Measure.isAddLeftInvariant_eq_smul (volume.map D) volume
  have b : Integrable u (volume.map D) := by rw [m]; exact a.smul_measure_nnreal
  refine ⟨b.comp_measurable D.continuous.measurable,?_⟩
  rw [←integral_map D.continuous.measurable.aemeasurable b.aestronglyMeasurable]
  conv => lhs; rw [m,integral_smul_nnreal_measure]
  rfl
end

abbrev Normal := Fin 4 → ℝ
abbrev Split := Point × Normal

scoped instance volPoint : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance
scoped instance volSplit : (volume : Measure Split).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  apply Measure.prod.instIsAddHaarMeasure

def splitLift (p : Params) : Y ≃L[ℝ] Split :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => ((z.1 / p.a, coord z.2 0), fun i => coord z.2 i.succ)
    invFun := fun x => (x.1.1*p.a,WithLp.toLp 2 (Fin.cons x.1.2 x.2))
    left_inv := by
      intro z
      apply Prod.ext
      · exact div_mul_cancel₀ _ p.speed.ne'
      ext i
      cases i using Fin.cases <;> simp [coord]
    right_inv := by intro y; simp [coord,mul_div_cancel_right₀ _ p.speed.ne']
    map_add' := by intros; ext <;> simp [coord,add_div]
    map_smul' := by intros; ext <;> simp [coord,mul_div_assoc]
  }

theorem norm_normal (p : Params) (z : Y) : ‖(splitLift p z).2‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => (PiLp.norm_apply_le z.2 i.succ).trans (norm_snd_le z)

def normalDecay (w : Normal) := (1+‖w‖)^(-(5:ℝ))
theorem normal_int : Integrable normalDecay :=
  integrable_one_add_norm (by simp [Normal]; norm_num : (Module.finrank ℝ Normal : ℝ) < 5)

end Ricci5.Kummer.Terminal
