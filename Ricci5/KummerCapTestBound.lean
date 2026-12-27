import Ricci5.KummerCapTestSize

/-! # Scale-uniform estimate for the Lichnerowicz leakage through a dyadic shell -/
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

def Controlled (a R : ℝ) (w₀ : Fin 3 → ℝ) (H : FrameJet.Field) (D : ℝ) :=
  ∀ y ∈ regularBox a, y.1 ∈ Icc (R/2) R →
    |contract (modeMatrix w₀) (H (coords y))| ≤ D

theorem point_bound (ha : 0 < a) (hR : 0 < R) (k : 0 ≤ M)
    (b : ∀ t, |deriv cutoff t|≤M ∧ |deriv (deriv cutoff) t|≤M)
    (e : Controlled a R w₀ H D) (m : y ∈ regularBox a) (l : y.1 ∈ Icc (R/2) R) :
    |tested a (errorFactor a R) w₀ H y| ≤
      24*M/R^2 * (a^2/(R/2)^4 * D) := by
  have g : 0 < y.1 := ha.trans m.1
  rw [tested,tensorMode,scale_contract,modeAmplitude,show coords y 0 = y.1 from rfl,
    abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^2/y.1^4)]
  gcongr
  · exact estimate ha m.1 hR k b
  · exact l.1
  · exact e y m l

theorem uniform : ∃ C > (0:ℝ), ∀ {a R D : ℝ} {w₀ : Fin 3 → ℝ} {H : FrameJet.Field},
    0 < a → 0 < R → 0 ≤ D → NormalTensor a H → Controlled a R w₀ H D →
    |mass a (cut R) w₀ (tensorLichnerowicz a H)| ≤ C * (a/R)^2 * D := by
  obtain ⟨M,k,b⟩ := derivatives_bounded
  refine ⟨6144*(M+1)*Real.pi^2,by positivity,?_⟩
  intro a R D w₀ H ha hR hd h e
  rw [(operator ha h hR w₀).2]
  refine le_trans (shell_bound ha hR (by positivity)
    (fun _ q => supported_error hR q)
    (fun _ m l => point_bound ha hR k b e m l)) ?_
  calc
    _ = 6144*M*Real.pi^2 * (a/R)^2 * D := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

end Ricci5.CapTest
