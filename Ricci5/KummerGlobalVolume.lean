import Ricci5.KummerCoreArithmetic
import Ricci5.KummerLatticeVolume
import Ricci5.KummerCapVolumeIntegral
import Ricci5.KummerDensityDefect
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The integral of the determinant defect with respect to the flat
measure pulled back through the actual Kummer blowdown. Each of the
sixteen half-periods contributes the same Euclidean integral. -/
noncomputable section
open Set Metric MeasureTheory
namespace Ricci5.Kummer.CapVolume
open Hopf Radial RadialHodge

abbrev flatMeasure := resolvedMeasure (volume : Measure Torus)

private abbrev cube : Set Source := latticeCell

private theorem wrap_preserves : MeasurePreserving wrap (volume.restrict cube) volume :=
  lattice_preserves

open private wrapped_small from Ricci5.KummerBackgroundCover

private def singleDefect (P : BackgroundScale) (t : Torus) : ℝ :=
  if ‖t‖≤gateRadius/2 ∧ denomAt t≤2*P.S then density P.a P.S (denomAt t)-1 else 0

private theorem single_measurable (P : BackgroundScale) : Measurable (singleDefect P) :=
  Measurable.ite ((measurableSet_le continuous_norm.measurable measurable_const).inter
    (measurableSet_le continuous_denomAt.measurable measurable_const))
    (((density_smooth _ P.hS).continuous.measurable.comp continuous_denomAt.measurable).sub measurable_const)
    measurable_const

private theorem circle_norm (v : Source) (hv : v∈cube) (i : Fin 4) :
    ‖wrap v i‖ = |toBasis v i| := latticeCell_coord hv i

private theorem denom_in_cube {v : Source} (hv : v∈cube) (small : ‖wrap v‖≤gateRadius/2) :
    denomAt (wrap v)=mass v := by
  have c : centered (wrap v)=v := centered_small
    ((latticeCell_norm hv).symm.trans_le (small.trans (by norm_num [gateRadius])))
  have hs : ‖wrap v‖≤1/8 := small.trans (by core_bound)
  simp only [denomAt,c,max_eq_left (sub_nonpos.mpr hs),add_zero]

private theorem defect_on_cube (P : BackgroundScale) (v : Source) (hv : v∈cube) :
    singleDefect P (wrap v)=density P.a P.S (mass v)-1 := by
  by_cases sm : mass v≤2*P.S
  · have hm := sm.trans_lt P.fit
    have nr : ‖wrap v‖≤gateRadius/2 := (wrapped_small hm).le
    rw [singleDefect,if_pos ⟨nr,(denom_in_cube hv nr).trans_le sm⟩,denom_in_cube hv nr]
  have off : ¬(‖wrap v‖≤gateRadius/2 ∧ denomAt (wrap v)≤2*P.S) := by
    rintro ⟨n,d⟩
    exact sm ((denom_in_cube hv n).symm.trans_le d)
  rw [singleDefect,if_neg off,density_one_outer P.hS (le_of_not_ge sm),sub_self]

private theorem off_cube (P : BackgroundScale) {v : Source} (hv : v∉cube) :
    density P.a P.S (mass v)-1=0 := by
  apply sub_eq_zero.mpr
  apply density_one_outer P.hS
  by_contra! lt
  apply hv
  apply core_latticeCell
  apply (pi_norm_le_iff_of_nonneg coreRadius_pos.le).mpr
  intro i
  have e := (component_le_mass v i).trans_lt (lt.trans P.fit)
  rw [Real.norm_eq_abs]
  exact (sq_lt_sq.mp e).le.trans ((abs_of_pos (half_pos coreRadius_pos)).trans_le
    (half_le_self coreRadius_pos.le))

private theorem integral_single (P : BackgroundScale) :
    (∫ t, singleDefect P t)= -(Real.pi^2*P.a^4)/2 := by
  calc
    _ = ∫ v in cube, singleDefect P (wrap v) := by
      have h := integral_map (μ:=volume.restrict cube) wrap_preserves.measurable.aemeasurable (single_measurable P).aestronglyMeasurable
      rwa [wrap_preserves.map_eq] at h
    _ = ∫ v in cube, density P.a P.S (mass v)-1 :=
      setIntegral_congr_fun latticeCell_measurable (defect_on_cube P)
    _ = ∫ v : Source, density P.a P.S (mass v)-1 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => off_cube P hx)
    _ = _ := cap_integral P.a P.hS

private theorem single_integrable (P : BackgroundScale) : Integrable (singleDefect P) volume := by
  apply Integrable.of_bound (single_measurable P).aestronglyMeasurable
    (P.a^4*cutoffDerivativeBound/(2*P.S^2))
  apply Filter.Eventually.of_forall
  intro t
  by_cases h : ‖t‖≤gateRadius/2 ∧ denomAt t≤2*P.S
  · rw [singleDefect,if_pos h,Real.norm_eq_abs]
    by_cases d : 0<denomAt t
    · exact density_error _ _ P.hS d cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2
    rw [density_one_inner P.hS ((le_of_not_gt d).trans P.hS.le),sub_self,abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) cutoffDerivativeBound_spec.1) (by positivity)
  rw [singleDefect,if_neg h,norm_zero]
  exact div_nonneg (mul_nonneg (by positivity) cutoffDerivativeBound_spec.1) (by positivity)

private def cover (t : Torus) : Resolved := lift Hopf.north (quotientPoint t)

private theorem cover_preserves : MeasurePreserving cover volume flatMeasure := by
  exact (measurable_lift Hopf.north).measurePreserving (quotientMeasure volume) |>.comp
    (measurable_quotientPoint.measurePreserving volume)

private theorem density_on_cover (P : BackgroundScale) (t : Torus) :
    P.relativeDensity (cover t)-1=∑ b : Tip, singleDefect P (halfPeriod b+t) := by
  simp only [BackgroundScale.relativeDensity,add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro b _
  have hc : cover t∈closedCore P.S b ↔ ‖halfPeriod b+t‖≤gateRadius/2 ∧ denomAt (halfPeriod b+t)≤2*P.S := Iff.rfl
  have hd : denominator b (blowdown (cover t))=denomAt (halfPeriod b+t) := rfl
  simp only [hc,hd,singleDefect]

theorem integrated_volume_defect (P : BackgroundScale) :
    (∫ y, P.relativeDensity y-1 ∂flatMeasure)= -8*Real.pi^2*P.a^4 := by
  have tr (b : Tip) : MeasurePreserving (fun t : Torus => halfPeriod b+t) volume volume :=
    measurePreserving_add_left _ _
  have value (b : Tip) : (∫ t : Torus, singleDefect P (halfPeriod b+t))= -(Real.pi^2*P.a^4)/2 := by
    have h := integral_map (μ:=(volume : Measure Torus)) (tr b).measurable.aemeasurable (single_measurable P).aestronglyMeasurable
    rw [(tr b).map_eq] at h
    exact h.symm.trans (integral_single P)
  calc
    _ = ∫ t, P.relativeDensity (cover t)-1 := by
      have h := integral_map (μ:=(volume : Measure Torus)) (f:=fun y => P.relativeDensity y-(1:ℝ)) cover_preserves.measurable.aemeasurable (P.measurable_relativeDensity.sub measurable_const).aestronglyMeasurable
      rwa [cover_preserves.map_eq] at h
    _ = ∑ b : Tip, ∫ t : Torus, singleDefect P (halfPeriod b+t) := by
      simp_rw [density_on_cover]
      exact integral_finset_sum _ (fun b _ => (tr b).integrable_comp_of_integrable (single_integrable P))
    _ = _ := by simp [value]; ring

instance flatMeasure_probability : IsProbabilityMeasure flatMeasure := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  rw [←cover_preserves.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff cover_preserves.measurable.aemeasurable).mpr inferInstance

theorem density_integrable (P : BackgroundScale) : Integrable P.relativeDensity flatMeasure := by
  apply Integrable.of_bound P.measurable_relativeDensity.aestronglyMeasurable
    (1+P.a^4*cutoffDerivativeBound/(2*P.S^2))
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs,abs_of_pos (P.relativeDensity_positive y)]
  linarith [(abs_le.mp (P.uniform_relativeDensity y)).2]

/-- Average determinant against the unit-mass flat orbifold measure. -/
def mean (P : BackgroundScale) := 1-8*Real.pi^2*P.a^4

theorem integral_density (P : BackgroundScale) : (∫ y, P.relativeDensity y ∂flatMeasure)=mean P := by
  have h := integrated_volume_defect P
  rw [integral_sub (density_integrable P) (integrable_const 1)] at h
  simpa [mean] using (by linarith [show (∫ _ : Resolved, (1:ℝ) ∂flatMeasure)=1 by simp] :
    (∫ y, P.relativeDensity y ∂flatMeasure)=1-8*Real.pi^2*P.a^4)

theorem mean_pos (P : BackgroundScale) : 0<mean P := by
  rw [←integral_density,integral_pos_iff_support_of_nonneg (fun y => (P.relativeDensity_positive y).le)
    (density_integrable P)]
  have full : Function.support P.relativeDensity=univ := by
    ext y
    simp [Function.mem_support,(P.relativeDensity_positive y).ne']
  simp [full]

theorem mean_lt_one (P : BackgroundScale) : mean P<1 := by
  unfold mean
  linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<8) (sq_pos_of_pos Real.pi_pos)) (pow_pos P.ha 4)]

end Ricci5.Kummer.CapVolume
