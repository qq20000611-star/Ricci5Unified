import Ricci5.KummerCapTestSlope
import Ricci5.KummerCapTestMode

/-! # Green identity for the three exact kernel modes at arbitrary scale -/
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

variable {w₀ : Fin 3 → ℝ}

def bulk (a : ℝ) (u : ℝ → ℝ) (w₀ : Fin 3 → ℝ) (H : FrameJet.Field) (y : EulerShell) :=
  u y.1 * contract (tensorMode a w₀ (coords y)) (tensorLichnerowicz a H (coords y))

def edge (a : ℝ) (u : ℝ → ℝ) (w₀ : Fin 3 → ℝ) (H : FrameJet.Field) (y : EulerShell) :=
  deriv u y.1 * speed a y.1 * current a (tensorMode a w₀) H (coords y) 0

theorem identity (ha : 0 < a) (h : NormalTensor a H) (d : ContDiff ℝ 1 u)
    (q : ∀ x, r < x → u x = 0) (w₀ : Fin 3 → ℝ) :
    Integrable (bulk a u w₀ H + edge a u w₀ H) (metricEndVolume a a) ∧
    (∫ y, (bulk a u w₀ H + edge a u w₀ H) y ∂metricEndVolume a a) = 0 := by
  let p := representative ha w₀
  have d₀ (x : Space4) : HasDerivAt u (deriv u (x 0)) (x 0) :=
    (d.differentiable one_ne_zero _).hasDerivAt
  have t : ∀ y ∈ regularBox a, VD (flow a u (tensorMode a w₀) H) (coords y) :=
    fun y m => times_diff (radial_diff (d₀ _))
      (current_diff ha (coords_chart m) (p.tensor.c2 m) (h.tensor.c2 m))
  have l := compact ha (normal p h d) t (r:=r) (by
    intro x b
    rw [flow,times,Kato.radial,q _ b,zero_smul])
  have k : total a (flow a u (tensorMode a w₀) H) =ᵐ[metricEndVolume a a]
      bulk a u w₀ H + edge a u w₀ H := by
    filter_upwards [ae_box ha] with y m
    have b := coords_chart m
    have j := p.tensor.c2 m
    have g := h.tensor.c2 m
    rw [total,flow,localize ha b (d₀ _) (current_diff ha b j g),
      div_current ha b j g,tensorMode_kernel ha b,
      show ∀ A, contract A 0 = 0 by simp [contract,colDot],sub_zero]
    rfl
  exact ⟨l.1.congr k,(integral_congr_ae k).symm.trans l.2⟩

end Ricci5.CapTest
