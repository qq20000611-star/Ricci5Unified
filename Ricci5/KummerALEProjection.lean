import Ricci5.KummerALEAcceleration
import Ricci5.KummerALERadial

/-! # Exact projection of the full axial quadratic expression onto the three modes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm
variable {dz dt V : ℝ} {uz ut dv : Spin}

def density (a dz dt V : ℝ) (uz ut dv v : Spin) (r : ℝ) :=
  shell a v (residual a dz dt V uz ut dv r) r

theorem density_eq (ha : 0 < a) (hr : a < r) :
    density a dz dt V uz ut dv v r =
    radialEnergy a r * (v ⬝ᵥ forcing (a^2) dz dt V uz ut dv) -
    signedMass a r * (dz/a^2 * (v ⬝ᵥ velocity (a^2) dz uz)) := by
  have p := ha.trans hr
  rw [density,residual,shell_eq ha hr,baseline_components,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  norm_num [modeAmplitude,tailRate,signedMass,radialEnergy,_root_.zpow_neg]
  field_simp

theorem density_ae (ha : 0 < a) (hr : a ≤ r) :
    density a dz dt V uz ut dv v =ᵐ[volume.restrict (Ioi r)] fun x =>
    radialEnergy a x * (v ⬝ᵥ forcing (a^2) dz dt V uz ut dv) -
    signedMass a x * (dz/a^2 * (v ⬝ᵥ velocity (a^2) dz uz)) := by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact density_eq ha (hr.trans_lt hx)

theorem density_integrable (ha : 0 < a) :
    IntegrableOn (density a dz dt V uz ut dv v) (Ioi a) :=
  Integrable.congr (((radialEnergy_integrable ha).mul_const _).sub
    ((signed_integrable ha).mul_const _)) (density_ae ha le_rfl).symm

theorem density_total (ha : 0 < a) : ∫ r in Ioi a, density a dz dt V uz ut dv v r =
    Real.pi^2 * (v ⬝ᵥ forcing (a^2) dz dt V uz ut dv) := by
  rw [integral_congr_ae (density_ae ha le_rfl),
    integral_sub ((radialEnergy_integrable ha).mul_const _) ((signed_integrable ha).mul_const _),
    integral_mul_const,integral_mul_const,signed_zero ha,radialEnergy_tail a ha,
    div_self ha.ne',one_pow,mul_one,zero_mul,sub_zero]

theorem end_loss (ha : 0 < a) (hr : a ≤ r) :
    ∫ y in Ioi r, density a dz dt V uz ut dv v y =
    Real.pi^2*(a/r)^4 * (v ⬝ᵥ forcing (a^2) dz dt V uz ut dv) -
    Real.pi^2*((a/r)^4-(a/r)^8) * (dz/a^2 * (v ⬝ᵥ velocity (a^2) dz uz)) := by
  rw [integral_congr_ae (density_ae ha hr),
    integral_sub (((radialEnergy_integrable ha).mono_set (Ioi_subset_Ioi hr)).mul_const _)
      (((signed_integrable ha).mono_set (Ioi_subset_Ioi hr)).mul_const _),
    integral_mul_const,integral_mul_const,signed_tail ha hr,radialEnergy_tail a (ha.trans_le hr)]

end Ricci5.ALE
