import Ricci5.KummerCapTestGreen
import Ricci5.KummerCapTestTransfer
import Ricci5.EguchiHansonCutModeEstimate

/-! # Error supported solely on the dyadic annulus of a physical test -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

def tested (a : ℝ) (u : ℝ → ℝ) (w₀ : Fin 3 → ℝ) (H : FrameJet.Field) (y : EulerShell) :=
  u y.1 * contract (tensorMode a w₀ (coords y)) (H (coords y))

theorem cut_smooth (R : ℝ) : ContDiff ℝ 1 (cut R) :=
  (cutoff_two.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
    ((contDiff_const.mul contDiff_id).div_const R)

theorem cut_off (hR : 0 < R) (h : R < t) : cut R t = 0 :=
  cutoff_outer ((le_div_iff₀ hR).mpr (by linarith))

theorem cut_full (hR : 0 < R) (h : t ≤ R/2) : cut R t = 1 :=
  cutoff_inner ((div_le_one hR).mpr (by linarith))

theorem cut_green (ha : 0 < a) (h : NormalTensor a H) (hR : 0 < R) (w₀ : Fin 3 → ℝ) :
    Integrable (bulk a (cut R) w₀ H - tested a (errorFactor a R) w₀ H)
      (metricEndVolume a a) ∧
    (∫ y, (bulk a (cut R) w₀ H - tested a (errorFactor a R) w₀ H) y
      ∂metricEndVolume a a) = 0 := by
  let P := EguchiHanson.AngularForms.RadialTest.mode (testAmplitude (a^2) R) w₀
  have k : ∀ x : Space4, R < x 0 → P x = 0 := by
    intro x t
    rw [show P x = testAmplitude (a^2) R (x 0) • modeMatrix w₀ from rfl,
      testAmplitude,cut_off hR t,zero_mul,zero_smul]
  have z := green ha h (ShellTests.normal_test ha (a^2) R w₀) k
  suffices e : (fun y => contract (P (coords y)) (tensorLichnerowicz a H (coords y)) -
      contract (H (coords y)) (tensorLichnerowicz a P (coords y))) =ᵐ[metricEndVolume a a]
        bulk a (cut R) w₀ H - tested a (errorFactor a R) w₀ H from
    ⟨z.1.congr e,(integral_congr_ae e).symm.trans z.2⟩
  filter_upwards [ae_box ha] with y m
  unfold P
  rw [contract_flip (H _),
    test_lich ha (coords_chart m)]
  simp only [EguchiHanson.AngularForms.RadialTest.mode,testAmplitude,Pi.sub_apply,bulk,tested,tensorMode,
    modeAmplitude,scale_contract,show coords y 0 = y.1 from rfl,mul_assoc]

end Ricci5.CapTest
