import Ricci5.KummerCapTestPrincipal

/-! # Exact scalar and vector feedback for the fixed-coordinate operator -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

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

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}

def Deck (a : ℝ) (Q : Space4 → Mat4) :=
  Nonempty (NormalTensor a (Spatial.project a (transform a Q))) ∧
    ∀ x ∈ chart 0, Regular Q x

theorem mass_frame (ha : 0 < a) (Q : Space4 → Mat4) (w₀ : Spin) (u : ℝ → ℝ) :
    ALE.moment a w₀ (localizeMat (a^2) u Q) =
      mass a u w₀ (Spatial.project a (transform a Q)) := by
  rw [moment ha]
  apply integral_congr_ae
  filter_upwards [ae_box ha] with y m
  simp only [tested,coordinates ha (coords_chart m)]

theorem mass_linear (ha : 0 < a) (d : Deck a Q) (ξ : Frame Space4 I)
    (w₀ : Spin) (u : ℝ → ℝ) :
    ALE.moment a w₀ (localizeMat (a^2) u (linear ξ (a^2) Q)) =
      mass a u w₀ (tensorLichnerowicz a (Spatial.project a (transform a Q))) := by
  rw [moment ha]
  apply integral_congr_ae
  filter_upwards [ae_box ha] with y m
  simp only [tested,match_frame ha (coords_chart m) (d.2 _ (ALE.from_mem ha (coords_chart m)))]

def read (v : Spin) (u : ℝ → ℝ) (Q : Space4 → Mat4) :=
  ALE.project v (localizeMat (ALE.radius v ^ 2) u Q)

theorem feedback {v : Spin} (h : ALE.regular v) (d : Deck (ALE.radius v) Q) (k : 0 < R)
    (ξ : Frame Space4 I) :
    read v (cut R) (linear ξ (ALE.radius v ^ 2) Q) =
      read v (errorFactor (ALE.radius v) R) Q := by
  have a : 0 < ALE.radius v := Real.sqrt_pos.mpr h.positive
  unfold read ALE.project
  congr 1
  funext i
  rw [← ALE.radius,mass_linear a d,mass_frame a,(operator a d.1.some k _).2]

theorem injection {v : Spin} (h : ALE.regular v) (k : 12 * ALE.radius v ≤ R) (w : Spin) :
    read v (cut R) (ALE.inject v w) = w := by
  have a : 0 < ALE.radius v := Real.sqrt_pos.mpr h.positive
  have e : localizeMat (ALE.radius v ^ 2) (cut R) (ALE.inject v w) = ALE.inject v w := by
    funext x
    rw [localizeMat]
    by_cases p : 6 * ALE.radius v ≤ ALE.rad (ALE.radius v ^ 2) (x 0)
    · rw [ALE.inject_support h p,smul_zero]
    rw [cut_full (by linarith : 0 < R) (by linarith),one_smul]
  rw [read,e,ALE.project_inject h]

end Ricci5.CapTest
