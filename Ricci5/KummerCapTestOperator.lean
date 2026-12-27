import Ricci5.KummerCapTestCut

/-! # Exact zero-order formula for the transverse projection -/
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

def mass (a : ℝ) (u : ℝ → ℝ) (w₀ : Fin 3 → ℝ) (H : FrameJet.Field) :=
  ∫ y, tested a u w₀ H y ∂metricEndVolume a a

theorem operator (ha : 0 < a) (h : NormalTensor a H) (hR : 0 < R) (w₀ : Fin 3 → ℝ) :
    Integrable (tested a (errorFactor a R) w₀ H) (metricEndVolume a a) ∧
    mass a (cut R) w₀ (tensorLichnerowicz a H) = mass a (errorFactor a R) w₀ H := by
  have b := (transfer ha h (cut_smooth R) (fun _ e => cut_off hR e) w₀).1
  obtain ⟨d,t⟩ := cut_green ha h hR w₀
  have e : Integrable (tested a (errorFactor a R) w₀ H) (metricEndVolume a a) := by
    simpa only [sub_sub_cancel] using b.sub d
  rw [integral_sub' b e] at t
  exact ⟨e,sub_eq_zero.mp t⟩

theorem supported_error (hR : 0 < R) (b : y.1 ∉ Icc (R/2) R) :
    tested a (errorFactor a R) w₀ H y = 0 := by
  rw [tested,off hR b,zero_mul]

theorem annihilate (ha : 0 < a) (h : NormalTensor a H) (hR : 0 < R)
    (q : ∀ y ∈ regularBox a, y.1 ∈ Icc (R/2) R → H (coords y) = 0) (w₀ : Fin 3 → ℝ) :
    mass a (cut R) w₀ (tensorLichnerowicz a H) = 0 := by
  rw [(operator ha h hR w₀).2]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_box ha] with y m
  by_cases b : y.1 ∈ Icc (R/2) R
  · simp [tested,q _ m b,contract,colDot]
  exact supported_error hR b

end Ricci5.CapTest
