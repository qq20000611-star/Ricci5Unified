import Ricci5.EguchiHansonStationaryGreen

/-! Passing to infinity in Green's identity for L² jets. The
undifferentiated field is now in L², as appropriate for the time
and axial derivatives of the ancient solution. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

open Ricci5.Kummer.Radial
variable {μ : Measure EulerShell} {F G : EulerShell → ℝ}

def cutoffPair (F G : EulerShell → ℝ) (n : ℕ) (y : EulerShell) :=
  exhaust n y ^ 2*F y + 2*exhaust n y*exhaustSlope n y*G y

theorem cutoff_pair_bound {M : ℝ} (b : ∀ t, |deriv cutoff t|≤M) (F G : EulerShell → ℝ)
    (n : ℕ) (y : EulerShell) :
    ‖cutoffPair F G n y‖≤‖F y‖+2*M*‖G y‖ := by
  have m : 0≤M := (abs_nonneg _).trans (b 0)
  have p : 0≤exhaust n y := cutoff_nonneg _
  have l : exhaust n y≤1 := cutoff_le_one _
  have w : |exhaustSlope n y|≤M := by
    rw [exhaustSlope,abs_div,abs_of_pos (by positivity : 0<(n+1:ℝ))]
    exact (div_le_self (abs_nonneg _) (by simp)).trans (b _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_eq_abs (exhaust n y ^ 2),Real.norm_eq_abs (2*exhaust n y*exhaustSlope n y),abs_of_nonneg (sq_nonneg _),
    abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) p)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p l))
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_of_le_one_right (by norm_num) l) w
      (abs_nonneg _) (by norm_num)) (norm_nonneg _))

theorem cutoff_limit (f : Integrable F μ) (g : Integrable G μ) :
    Tendsto (fun n => ∫ y, cutoffPair F G n y ∂μ) atTop (𝓝 (∫ y, F y ∂μ)) := by
  obtain ⟨M,_,b⟩ := exists_derivative_bound
  refine tendsto_integral_of_dominated_convergence (fun y => ‖F y‖+2*M*‖G y‖) ?_
    (f.norm.add (g.norm.const_mul (2*M))) (fun n => ae_of_all _ (cutoff_pair_bound b F G n)) ?_
  · intro n
    have ce : Continuous (exhaust n) := cutoff_smooth.continuous.comp (continuous_fst.div_const _)
    have cs : Continuous (exhaustSlope n) :=
      ((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const _)).div_const _
    exact (((ce.pow 2).aestronglyMeasurable.mul f.aestronglyMeasurable).add
      (((continuous_const.mul ce).mul cs).aestronglyMeasurable.mul g.aestronglyMeasurable))
  · apply ae_of_all
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [exhaust_eventually y] with n hn
    simp [cutoffPair,hn.1,hn.2]

theorem remove_cutoff (f : Integrable F μ) (g : Integrable G μ)
    (e : ∀ n, (∫ y, cutoffPair F G n y ∂μ)=0) : (∫ y, F y ∂μ)=0 := by
  have h := cutoff_limit f g
  simp_rw [e] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Ricci5.EguchiHanson.AngularForms.FrameJet
