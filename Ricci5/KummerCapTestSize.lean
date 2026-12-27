import Ricci5.KummerCapTestOperator
import Ricci5.EguchiHansonMetricShells

/-! # Localized integrated bound with exact power gain -/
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

def band (R : ℝ) : Set EulerShell := Prod.fst ⁻¹' Icc (R/2) R

theorem band_volume (ha : 0 < a) (hR : 0 < R) :
    metricEndVolume a a (band R) ≤ ENNReal.ofReal (Real.pi^2 * (2*R)^4) := by
  have b := radial_ball_bound a (R:=2*R) (by positivity)
  rw [← endVolume_eq ha le_rfl] at b
  apply le_trans _ b
  apply measure_mono
  intro y m
  have p : y.1 ∈ Icc (R/2) R := m
  exact ⟨⟨by linarith [p.1],by linarith [p.2]⟩,mem_univ _⟩

theorem shell_bound {F : EulerShell → ℝ} (ha : 0 < a) (hR : 0 < R) (d : 0 ≤ M)
    (e : ∀ y, y.1 ∉ Icc (R/2) R → F y = 0)
    (f : ∀ y ∈ regularBox a, y.1 ∈ Icc (R/2) R → |F y| ≤ M) :
    |∫ y, F y ∂metricEndVolume a a| ≤ M * (Real.pi^2 * (2*R)^4) := by
  have z := band_volume ha hR
  rw [←Real.norm_eq_abs,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=band R) e]
  refine le_trans (norm_setIntegral_le_of_norm_le_const_ae' (C:=M)
    (lt_of_le_of_lt z ENNReal.ofReal_lt_top) ?_) ?_
  swap
  · apply mul_le_mul_of_nonneg_left _ d
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top z).trans (by
      rw [ENNReal.toReal_ofReal (by positivity)])
  filter_upwards [ae_box ha] with y m
  intro k
  rw [Real.norm_eq_abs]
  exact f y m k

end Ricci5.CapTest
