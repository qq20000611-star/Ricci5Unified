import Ricci5.KummerAveragingEstimate

/-! # A fixed integral for the normalized Eguchi–Hanson radial majorant -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

def majorant (a : ℝ) (q : EulerShell) := a⁻¹*price (a^2) q

theorem volume (h : 0 < a) : Integrable (majorant a) VolumeRead.fixed ∧
    (∫ x, majorant a x ∂VolumeRead.fixed) = Real.pi^2 ∧ ∀ x, 0 < majorant a x := by
  obtain ⟨d,e⟩ := VolumeRead.price_int h
  refine ⟨d.const_mul _,?_,fun x => mul_pos (inv_pos.mpr h)
    (VolumeRead.price_pos (sq_pos_of_pos h) x)⟩
  unfold majorant
  rw [integral_const_mul,e]
  field_simp

def radius (a : ℝ) (q : EulerShell) := rad (a^2) q.1

theorem positive (h : 0 < a) (q : EulerShell) : 0 < radius a q :=
  ALE.rad_pos (sq_pos_of_pos h) _

theorem cycle (h : 0 < a) (q : EulerShell) :
    (q.1 / radius a q ^ 2)^2 + (a / radius a q)^4 = 1 := by
  have d := positive h q
  field_simp
  unfold radius
  rw [ALE.rad_four]
  ring

theorem low (h : 0 < a) (q : EulerShell) : a ≤ radius a q := by
  refine le_of_pow_le_pow_left₀ (n:=4) (by decide) (positive h q).le ?_
  rw [radius,ALE.rad_four]
  nlinarith [sq_nonneg q.1]

theorem ratio (h : 0 < a) (q : EulerShell) (f d : ℝ) :
    (d/a^2*f)/majorant a q =
    (radius a q^4/a^2) * (radius a q/a*d*f) := by
  have j := positive h q
  unfold majorant price
  change _ / (a⁻¹*(a^2/radius a q^5)) = _
  field_simp

end Ricci5.Averaging
