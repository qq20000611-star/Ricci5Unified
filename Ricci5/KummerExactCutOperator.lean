import Ricci5.KummerExactCutThermal
import Ricci5.KummerExactCutCombine

/-! # Exact radial feedback for the lossless cutoff and the true tensor operator -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.ExactCut

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin signedMass density)
variable {dz dt V₀ : ℝ} {uz ut dv v₀ : Spin}

theorem commutation (ha : 0 < a) (h : NormalTensor a H) (hR : 0 < R) (w₀ : Spin) :
    Integrable (tested a (flux a R) w₀ H) (metricEndVolume a a) ∧
    mass a (mask R) w₀ (tensorLichnerowicz a H) = mass a (flux a R) w₀ H := by
  have g (k : ℝ) (u : 0 < k) :
      Integrable (tested a (cut k) w₀ (tensorLichnerowicz a H)) (metricEndVolume a a) :=
    (transfer ha h (cut_smooth k) (fun _ t => cut_off u t) w₀).1
  have k : 0 < 2*R := by positivity
  have j : 0 < 4*R := by positivity
  obtain ⟨i₁,v₁⟩ := operator ha h hR w₀
  obtain ⟨i₂,v₂⟩ := operator ha h k w₀
  obtain ⟨i₃,v₃⟩ := operator ha h j w₀
  have b := mass_eq i₁ i₂ i₃
  refine ⟨b.1,?_⟩
  rw [funext (mask_eq R),(mass_eq (g _ hR) (g _ k) (g _ j)).2,v₁,v₂,v₃]
  exact b.2.symm

theorem injected {α : Spin} (h : ALE.regular α) (k : 12 * ALE.radius α ≤ R) (w : Spin) :
    CapTest.read α (mask R) (ALE.inject α w) = w := by
  have a : 0 < ALE.radius α := Real.sqrt_pos.mpr h.positive
  have e : localizeMat (ALE.radius α ^ 2) (mask R) (ALE.inject α w) = ALE.inject α w := by
    funext x
    rw [localizeMat]
    by_cases p : 6 * ALE.radius α ≤ ALE.rad (ALE.radius α ^ 2) (x 0)
    · rw [ALE.inject_support h p,smul_zero]
    rw [full (by linarith : 0 < R) (by linarith),one_smul]
  rw [CapTest.read,e,ALE.project_inject h]

end Ricci5.ExactCut
