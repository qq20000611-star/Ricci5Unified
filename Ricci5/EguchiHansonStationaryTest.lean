import Ricci5.EguchiHansonHodgeCutoff

/-! A single weak pairing with d(η²F) suffices. Only local energy and
measurability are used to split the pairing. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.Kummer.Radial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a C : ℝ} {W U : EulerShell → H}

def squaredTest (W U : EulerShell → H) (n : ℕ) (y : EulerShell) :=
  (exhaust n y)^2 • W y+(2*exhaust n y*exhaustSlope n y) • U y

structure StationaryTest (a : ℝ) (W U : EulerShell → H) : Prop where
  field : AEStronglyMeasurable W (metricEndVolume a a)
  symbol : AEStronglyMeasurable U (metricEndVolume a a)
  localEnergy : ∀ n, Integrable (testEnergy W n) (metricEndVolume a a)
  pairing : ∀ n, (∫ y, ⟪W y,squaredTest W U n y⟫ ∂metricEndVolume a a)=0

theorem StationaryTest.vanish (test : StationaryTest a W U) (ha : 0<a) (hc : 0≤C)
    (bound : ∀ y : EulerShell, 1≤y.1 → ‖U y‖≤C/y.1^2) :
    ∀ᵐ y ∂metricEndVolume a a, W y=0 := by
  have bi : ∀ n, Integrable (fun y => ‖cutError U n y‖^2) (metricEndVolume a a) := by
    have m := test.symbol
    rw [endVolume_eq ha le_rfl] at m ⊢
    exact (cutError_limit ha hc m bound).1
  have ci (n) : Integrable (crossTerm W (cutError U n) n) (metricEndVolume a a) := by
    have cont : Continuous (exhaustSlope n) :=
      ((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const _)).div_const _
    have ce : Continuous (exhaust n) := cutoff_smooth.continuous.comp (continuous_fst.div_const _)
    apply ((test.localEnergy n).add (bi n)).mono'
    · exact ce.aestronglyMeasurable.mul
        (test.field.inner (cont.aestronglyMeasurable.smul test.symbol))
    · apply ae_of_all
      intro y
      have p : 0≤exhaust n y := cutoff_nonneg _
      rw [crossTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg p,Pi.add_apply,testEnergy]
      apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) p).trans
      nlinarith only [sq_nonneg (exhaust n y*‖W y‖-‖cutError U n y‖),
        sq_nonneg (exhaust n y*‖W y‖),sq_nonneg ‖cutError U n y‖]
  apply hodge_cutoff ha hc test.symbol bound test.localEnergy ci
  intro n
  have e (y) : ⟪W y,squaredTest W U n y⟫=
      testEnergy W n y+2*crossTerm W (cutError U n) n y := by
    rw [squaredTest,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,crossTerm,cutError,real_inner_smul_right,testEnergy]
    ring
  have sum := test.pairing n
  simp_rw [e] at sum
  rw [integral_add (test.localEnergy n) ((ci n).const_mul 2),integral_const_mul] at sum
  exact sum

end Ricci5.EguchiHanson.PeriodForm
