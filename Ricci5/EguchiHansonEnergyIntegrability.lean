import Ricci5.EguchiHansonStationaryGreen

/-! Integrability is proved separately, since an integral which vanishes
by the convention for non-integrable functions would give no information. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open scoped Quaternion RealInnerProductSpace
open Ricci5.Kummer.Radial
variable {a : ℝ} {H : Field}

theorem pair_integrable (ha : 0<a)
    (h : ∀ y∈regularBox a, C2 H (coords y))
    (hs : ∀ y∈regularBox a, ∀ᶠ z in 𝓝 (coords y), LeftForm (H z))
    (eq : ∀ y∈regularBox a, tensorLichnerowicz a H (coords y)=0)
    (n : ℕ) (i : ∀ k, IntegrableOn (boxGrad a (testFlux a H n) k) (regularBox a)) :
    Integrable (fun y => ⟪divergenceForm a H y,
      squaredTest (divergenceForm a H) (radialTerm a H) n y⟫) (metricEndVolume a a) := by
  have dm : Measurable (fun y => ENNReal.ofReal (boxDensity y)) := by unfold boxDensity; fun_prop
  rw [box_eq ha]
  apply (integrable_withDensity_iff_integrable_smul' dm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
  have si : IntegrableOn (fun y => ∑ k,boxGrad a (testFlux a H n) k y) (regularBox a) :=
    integrable_finset_sum _ (fun k _ => i k)
  refine si.integrable.congr ?_
  filter_upwards [ae_restrict_mem (open_box a).measurableSet] with y m
  simp only [ENNReal.toReal_ofReal (box_density_pos ha m).le,smul_eq_mul]
  rw [testFlux_pair ha m (h y m) (hs y m) (eq y m)]
  exact (divergence_density ha (coords_chart m) (testFlux_diff ha m (h y m) n)).symm

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W U : EulerShell → E} {μ : Measure EulerShell} {n : ℕ}

theorem pair_bound (n : ℕ) (y : EulerShell) (W U : EulerShell → E) :
    testEnergy W n y ≤ 2*‖⟪W y,squaredTest W U n y⟫‖+4*‖cutError U n y‖^2 := by
  have p : 0≤exhaust n y := cutoff_nonneg _
  have e : ⟪W y,squaredTest W U n y⟫=testEnergy W n y+
      2*exhaust n y*⟪W y,cutError U n y⟫ := by
    rw [squaredTest,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,cutError,real_inner_smul_right,testEnergy]
    ring
  have lb := mul_le_mul_of_nonneg_left (abs_le.mp (abs_real_inner_le_norm (W y) (cutError U n y))).1 p
  rw [Real.norm_eq_abs,e]
  have ab := le_abs_self (testEnergy W n y+2*exhaust n y*⟪W y,cutError U n y⟫)
  unfold testEnergy at *
  nlinarith only [lb,ab,sq_nonneg (exhaust n y*‖W y‖-2*‖cutError U n y‖)]
  
theorem energy_integrable
    (me : AEStronglyMeasurable W μ)
    (i : Integrable (fun y => ⟪W y,squaredTest W U n y⟫) μ)
    (j : Integrable (fun y => ‖cutError U n y‖^2) μ) : Integrable (testEnergy W n) μ := by
  have c : Continuous (exhaust n) := cutoff_smooth.continuous.comp (continuous_fst.div_const _)
  apply ((i.norm.const_mul 2).add (j.const_mul 4)).mono'
  · exact (c.aestronglyMeasurable.mul me.norm).pow _
  · apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤testEnergy W n y from sq_nonneg _)]
    exact pair_bound n y W U
end

end Ricci5.EguchiHanson.AngularForms.FrameJet
