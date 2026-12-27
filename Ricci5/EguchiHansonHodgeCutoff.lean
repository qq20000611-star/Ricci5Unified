import Ricci5.EguchiHansonWeakCutoff
import Ricci5.CapHeatEndMoments

/-! Vanishing of the error in the radial test for a stationary field.
The input is a weak identity for compactly supported tests, an inverse
square bound on the radial symbol and local integrability at the bolt. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.Kummer.Radial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {U W : EulerShell → H} {a C M : ℝ}

def cutError (U : EulerShell → H) (n : ℕ) (y : EulerShell) := exhaustSlope n y • U y

theorem slope_bound (hm : 0≤M) (hd : ∀ t, |deriv cutoff t|≤M)
    (n : ℕ) (y : EulerShell) (hy : 0<y.1) : |exhaustSlope n y|≤2*M/y.1 := by
  have hp : 0<(n+1:ℝ) := by positivity
  by_cases hr : y.1≤2*(n+1:ℝ)
  · rw [exhaustSlope,abs_div,abs_of_pos hp,div_le_div_iff₀ hp hy]
    apply (mul_le_mul_of_nonneg_right (hd _) hy.le).trans
    linarith only [mul_le_mul_of_nonneg_left hr hm]
  · rw [exhaustSlope,deriv_cutoff_outer ((lt_div_iff₀ hp).mpr (lt_of_not_ge hr)),zero_div,abs_zero]
    positivity

theorem bound_cutError (hm : 0≤M) (hd : ∀ t, |deriv cutoff t|≤M) (hc : 0≤C)
    (bound : ∀ y : EulerShell, 1≤y.1 → ‖U y‖≤C/y.1^2)
    (n : ℕ) (y : EulerShell) (hy : 0<y.1) :
    ‖cutError U n y‖≤(2*M*C)*y.1^(-(3:ℝ)) := by
  have hp : 0<(n+1:ℝ) := by positivity
  rw [cutError,norm_smul,Real.norm_eq_abs]
  by_cases hr : 1≤y.1
  · apply (mul_le_mul (slope_bound hm hd n y hy) (bound y hr) (norm_nonneg _) (by positivity)).trans_eq
    rw [Real.rpow_neg hy.le,show (3:ℝ)=↑(3:ℕ) by norm_num,Real.rpow_natCast]
    field_simp
  · have small : y.1/(n+1:ℝ)<1 := (div_lt_one hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    rw [exhaustSlope,deriv_cutoff_inner small,zero_div,abs_zero,zero_mul]
    positivity

theorem cutError_limit (ha : 0<a) (hc : 0≤C)
    (meas : AEStronglyMeasurable U (endMeasure a))
    (bound : ∀ y : EulerShell, 1≤y.1 → ‖U y‖≤C/y.1^2) :
    (∀ n, Integrable (fun y => ‖cutError U n y‖^2) (endMeasure a)) ∧
    Tendsto (fun n => ∫ y, ‖cutError U n y‖^2 ∂endMeasure a) atTop (𝓝 0) := by
  obtain ⟨M,hm,hd⟩ := exists_derivative_bound
  have major := (radial_power_integrable ha (by norm_num : (4:ℝ)<6)).const_mul ((2*M*C)^2)
  have me (n) : AEStronglyMeasurable (fun y => ‖cutError U n y‖^2) (endMeasure a) := by
    have cont : Continuous (exhaustSlope n) :=
      ((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const _)).div_const _
    exact (cont.aestronglyMeasurable.smul meas).norm.pow _
  have dom (n) : ∀ᵐ y ∂endMeasure a, ‖‖cutError U n y‖^2‖≤(2*M*C)^2*y.1^(-(6:ℝ)) := by
    filter_upwards [end_radius (R:=a)] with y hy
    have hp := ha.trans hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have e := pow_le_pow_left₀ (norm_nonneg _) (bound_cutError hm hd hc bound n y hp) 2
    rw [mul_pow,←Real.rpow_mul_natCast hp.le,show -(3:ℝ)*↑(2:ℕ)= -6 by norm_num] at e
    exact e
  refine ⟨fun n => major.mono' (me n) (dom n),?_⟩
  rw [←integral_zero EulerShell ℝ (μ:=endMeasure a)]
  apply tendsto_integral_of_dominated_convergence _ me major dom
  apply ae_of_all
  intro y
  apply tendsto_const_nhds.congr'
  filter_upwards [exhaust_eventually y] with n hn
  simp [cutError,hn.2]

theorem hodge_cutoff (ha : 0<a) (hc : 0≤C)
    (meas : AEStronglyMeasurable U (metricEndVolume a a))
    (bound : ∀ y : EulerShell, 1≤y.1 → ‖U y‖≤C/y.1^2)
    (hi : ∀ n, Integrable (testEnergy W n) (metricEndVolume a a))
    (hcros : ∀ n, Integrable (crossTerm W (cutError U n) n) (metricEndVolume a a))
    (weak : ∀ n, (∫ y, testEnergy W n y ∂metricEndVolume a a)+
      2*(∫ y, crossTerm W (cutError U n) n y ∂metricEndVolume a a)=0) :
    ∀ᵐ y ∂metricEndVolume a a, W y=0 := by
  simp only [endVolume_eq ha le_rfl] at meas hi hcros weak ⊢
  obtain ⟨bi,limit⟩ := cutError_limit ha hc meas bound
  exact test_vanish (end_radius.mono (fun _ h => (ha.trans h).le)) hi hcros weak bi limit

end Ricci5.EguchiHanson.PeriodForm
