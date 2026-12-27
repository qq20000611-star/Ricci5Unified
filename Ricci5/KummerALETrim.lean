import Ricci5.KummerALETesting
import Ricci5.KummerMainCutoffs

/-! # Compact multipliers and their exact radial mass -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice

variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

open AngularForms.FrameJet
variable {f g : ℝ → ℝ} {U W : ℝ → Spin} {z : ℝ}

open Kummer.PeriodFrame Kummer.Main.Setup

def coreCut (a r : ℝ) := mask (r/(6*a))
def trimmed (a : ℝ) (u : Spin) (x : Space4) :=
  coreCut a (rad (a^2) (x 0)) • TT (a^2) u x

theorem cut_smooth (a : ℝ) : ContDiff ℝ ∞ (coreCut a) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _)))

theorem trimmed_zero (ha : 0 < a) (e : 6*a ≤ rad (a^2) (x 0)) :
    trimmed a u x = 0 := by
  rw [trimmed,coreCut,mask_zero ((one_le_div (by positivity)).mpr e),zero_smul]

theorem trim_lower (ha : 0 < a) : shellMass ≤ radialModelMass a (coreCut a) :=
  radialModelMass_lower ha (cut_smooth _).continuous.measurable (fun _ _ => mask_range _)
    (fun _ h => mask_full ((div_le_iff₀ (by positivity)).mpr (by linarith [h.2])))

def trimFrame (a : ℝ) (u : Spin) (r : ℝ) := coreCut a r • (modeAmplitude a r • tensor u)

theorem trim_frame (a : ℝ) (u : Spin) (x : Space4) :
    trimmed a u x = inBasis (E (a^2) x) (trimFrame a u (rad (a^2) (x 0))) := by
  simp only [trimmed,TT,mode,trimFrame,inBasis,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem trim_shell (ha : 0 < a) (h : a < r) (u v : Spin) :
    shell a v (trimFrame a u r) r = (coreCut a r * radialEnergy a r) * (v ⬝ᵥ u) := by
  rw [trimFrame,mul_assoc,←shell_scaled ha h]
  simp only [shell,Matrix.smul_apply,smul_eq_mul,←mul_assoc]
  simp only [mul_right_comm _ (coreCut a r),←Finset.sum_mul]
  ring

theorem trim_gram (ha : 0 < a) (u v : Spin) :
    moment a v (trimmed a u) = radialModelMass a (coreCut a) * (v ⬝ᵥ u) := by
  rw [moment_eq ha (M:=trimFrame a u) (fun x _ => trim_frame a u x),
    radialModelMass,←integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ h => trim_shell ha h u v

theorem trim_integrable (ha : 0 < a) (u : Spin) :
    Testable a (trimmed a u) := by
  apply radial_integrable ha (M:=trimFrame a u) (fun x _ => trim_frame a u x)
  intro v
  have l : ∀ᵐ r ∂volume.restrict (Ioi a), ‖coreCut a r‖ ≤ 1 := by
    refine ae_of_all _ fun r => ?_
    have k : coreCut a r ∈ Icc (0:ℝ) 1 := mask_range _
    rw [Real.norm_eq_abs,abs_of_nonneg k.1]
    exact k.2
  apply ((Integrable.bdd_mul (radialEnergy_integrable ha)
    (cut_smooth a).continuous.aestronglyMeasurable l).mul_const (v ⬝ᵥ u)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r h
  exact (trim_shell ha h u v).symm

end Ricci5.ALE
