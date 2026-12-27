import Ricci5.KummerKatoFatou

/-! # A uniform volume budget in dimension four and vanishing energy tails -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

abbrev μ := metricEndVolume 1 1

abbrev unit (n : ℕ) := (n:ℝ)+1

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit; positivity

def region (n : ℕ) := Ioo 0 (3*unit n) ×ˢ (univ : Set EulerAngles)

def shell (n : ℕ) : EulerShell → ℝ := (region n).indicator fun _ => (unit n ^ 4)⁻¹

theorem region_meas (n : ℕ) : MeasurableSet (region n) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem region_vol (n : ℕ) : μ (region n) ≤ ENNReal.ofReal (Real.pi^2*(3*unit n)^4) := by
  rw [μ,endVolume_eq one_pos le_rfl]
  exact radial_ball_bound 1 (mul_pos (by norm_num) (unit_pos n))

theorem shell_nonneg (n : ℕ) (y : EulerShell) : 0 ≤ shell n y :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (by positivity)) _

theorem shell_small (n : ℕ) : Integrable (shell n) μ ∧ (∫ y, shell n y ∂μ) ≤ 81 * Real.pi^2 := by
  have l := (region_vol n).trans_lt ENNReal.ofReal_lt_top
  refine ⟨(integrable_indicator_iff (region_meas n)).mpr (integrableOn_const l.ne),?_⟩
  rw [shell,integral_indicator (region_meas _),setIntegral_const,smul_eq_mul,measureReal_def]
  have p := unit_pos n
  have b := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (region_vol n)
  rw [ENNReal.toReal_ofReal (by positivity)] at b
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_
  field_simp
  ring

def far (n : ℕ) := {y : EulerShell | unit n ≤ y.1}

theorem far_meas (n : ℕ) : MeasurableSet (far n) :=
  measurableSet_le measurable_const measurable_fst

theorem far_gone (y : EulerShell) : ∀ᶠ n in atTop, y ∉ far n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y.1)] with n k
  exact not_le.mpr (lt_add_of_le_of_pos k zero_lt_one)

theorem far_limit {f : EulerShell → ℝ} (p : Integrable f μ) :
    Tendsto (fun n => ∫ y, (far n).indicator f y ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero EulerShell ℝ (μ:=μ)]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
    (fun n => (p.indicator (far_meas n)).aestronglyMeasurable) p.norm
    (fun n => ae_of_all _ fun y => norm_indicator_le_norm_self _ _) ?_
  apply ae_of_all
  intro y
  exact tendsto_const_nhds.congr' ((far_gone y).mono fun _ k =>
    (Set.indicator_of_notMem k f).symm)

end Ricci5.Kato
