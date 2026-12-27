import Ricci5.KummerVolumeReadMass

/-! # Exact diagonal change of the material frame at a different area -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.VolumeRead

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

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open ALE (amp rad sign)
variable {A B : ℝ → ℝ} {G G' : ℝ → Space4 → Mat4}

open ALE (weight E Rate)
variable {c : ℝ} {i j : Fin 4}

def ratio (c b w : ℝ) (i : Fin 4) := weight c w i / weight b w i

theorem weight_pos (h : 0 < b) (k : 0 < w) (i : Fin 4) : 0 < weight b w i := by
  have p := ALE.rad_pos h w
  fin_cases i <;> simp [weight] <;> positivity

theorem reframe (c : ℝ) (hb : 0 < b) (hx : x ∈ chart 0) :
    E c x * (E b x)⁻¹ = diagonal (ratio c b (x 0)) := by
  have k : E c x = diagonal (ratio c b (x 0)) * E b x := by
    ext i j
    rw [Matrix.diagonal_mul,ALE.E_entry,ALE.E_entry,ratio,← mul_assoc,
      div_mul_cancel₀ _ (weight_pos hb hx.1 i).ne']
  rw [k,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (ALE.E_invert hb hx),Matrix.mul_one]

theorem different (hc : 0 < c) (hb : 0 < b) (hx : x ∈ chart 0) (Q : Space4 → Mat4) (i j : Fin 4) :
    adapt b Q x i j =
      ratio c b (x 0) i * ratio c b (x 0) j * adapt c Q x i j := by
  have e : adapt b Q x = inBasis (diagonal (ratio c b (x 0))) (adapt c Q x) := by
    rw [← reframe c hb hx,← composite,recover hc hx]
    rfl
  rw [e,inBasis,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

theorem ratio_rate (p : 0 < B t) (k : 0 < w) (e : HasDerivAt B d t) (c : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => ratio c (B s) w i)
      (-(sign i * (amp (B t) w * d / 2)) * ratio c (B t) w i) t := by
  have ne := (weight_pos p k i).ne'
  apply ((hasDerivAt_const t (weight c w i)).div (ALE.weight_rate e p w i) ne).congr_deriv
  unfold ratio
  field_simp
  ring

end Ricci5.VolumeRead
