import Ricci5.CapHeatEndMeasure
import Ricci5.KummerRadialProfile

/-! A weak first order energy test on the entire Euler chart. The
undifferentiated section does not need to be square integrable. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.Kummer.Radial

def exhaust (n : ℕ) (y : EulerShell) := cutoff (y.1/(n+1:ℝ))
def exhaustSlope (n : ℕ) (y : EulerShell) :=
  deriv cutoff (y.1/(n+1:ℝ))/(n+1:ℝ)

theorem exhaust_hasDerivAt (n : ℕ) (y : EulerShell) :
    HasDerivAt (fun t => exhaust n (t,y.2)) (exhaustSlope n y) y.1 := by
  have d := (cutoff_smooth.differentiable (by simp) (y.1/(n+1:ℝ))).hasDerivAt
  simpa only [exhaust,exhaustSlope,Function.comp_def,mul_one_div] using
    d.comp y.1 ((hasDerivAt_id' y.1).div_const (n+1:ℝ))

theorem exhaust_mono {m n : ℕ} (hmn : m≤n) (y : EulerShell) (hy : 0≤y.1) :
    exhaust m y≤exhaust n y := by
  have h : y.1/(n+1:ℝ)≤y.1/(m+1:ℝ) :=
    div_le_div_of_nonneg_left hy (by positivity) (by gcongr)
  exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right h 1)) 1

theorem exhaust_eventually (y : EulerShell) :
    ∀ᶠ n : ℕ in atTop, exhaust n y=1 ∧ exhaustSlope n y=0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y.1)] with n hn
  have s : y.1/(n+1:ℝ)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨cutoff_inner s.le,by rw [exhaustSlope,deriv_cutoff_inner s,zero_div]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure EulerShell}

def testEnergy (W : EulerShell → H) (n : ℕ) (y : EulerShell) :=
  (exhaust n y*‖W y‖)^2

def crossTerm (W B : EulerShell → H) (n : ℕ) (y : EulerShell) :=
  exhaust n y*⟪W y, B y⟫

theorem test_estimate {W B : EulerShell → H} {n : ℕ}
    (hi : Integrable (testEnergy W n) μ) (hb : Integrable (fun y => ‖B y‖^2) μ)
    (hc : Integrable (crossTerm W B n) μ)
    (weak : (∫ y, testEnergy W n y ∂μ)+2*(∫ y, crossTerm W B n y ∂μ)=0) :
    (∫ y, testEnergy W n y ∂μ)≤4*(∫ y, ‖B y‖^2 ∂μ) := by
  have e (y : EulerShell) : -(4*crossTerm W B n y)≤testEnergy W n y+4*‖B y‖^2 := by
    have lower := (abs_le.mp (abs_real_inner_le_norm (W y) (B y))).1
    have pos : 0≤exhaust n y := cutoff_nonneg _
    unfold crossTerm testEnergy
    nlinarith only [mul_le_mul_of_nonneg_left lower pos,sq_nonneg (exhaust n y*‖W y‖-2*‖B y‖)]
  have est := integral_mono (hc.const_mul 4).neg (hi.add (hb.const_mul 4)) e
  simp only [Pi.neg_apply, Pi.add_apply, integral_neg,integral_add hi (hb.const_mul 4),integral_const_mul] at est
  linarith

theorem test_vanish {W : EulerShell → H} {B : ℕ → EulerShell → H}
    (hr : ∀ᵐ y ∂μ, 0≤y.1)
    (hi : ∀ n, Integrable (testEnergy W n) μ)
    (hc : ∀ n, Integrable (crossTerm W (B n) n) μ)
    (weak : ∀ n, (∫ y, testEnergy W n y ∂μ)+2*(∫ y, crossTerm W (B n) n y ∂μ)=0)
    (hb : ∀ n, Integrable (fun y => ‖B n y‖^2) μ)
    (lim : Tendsto (fun n => ∫ y, ‖B n y‖^2 ∂μ) atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, W y=0 := by
  have energy (m : ℕ) : ∀ᵐ y ∂μ, testEnergy W m y=0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hi m)).mp
    refine le_antisymm ?_ (integral_nonneg (fun _ => sq_nonneg _))
    have tend := lim.const_mul 4
    rw [mul_zero] at tend
    apply ge_of_tendsto tend
    filter_upwards [eventually_ge_atTop m] with n hmn
    apply le_trans _ (test_estimate (hi n) (hb n) (hc n) (weak n))
    apply integral_mono_ae (hi m) (hi n)
    filter_upwards [hr] with y hy
    exact pow_le_pow_left₀ (mul_nonneg (cutoff_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (exhaust_mono hmn y hy) (norm_nonneg _)) 2
  filter_upwards [ae_all_iff.mpr energy] with y hy
  obtain ⟨m,hm,-⟩ := (exhaust_eventually y).exists
  simpa [testEnergy,hm] using hy m

end Ricci5.EguchiHanson.PeriodForm
