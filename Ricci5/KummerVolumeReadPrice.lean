import Ricci5.KummerVolumeReadEntry

/-! # An integrable majorant with the exact scale for inverse-radius tensor fields -/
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

open scoped ContDiff
variable {p q : Pair}

variable {L : Profile}

def price (b : ℝ) (y : EulerShell) := b / (rad b y.1)^5

theorem price_pos (h : 0 < b) (y : EulerShell) : 0 < price b y :=
  div_pos h (pow_pos (ALE.rad_pos h _) _)

theorem price_eq (ha : 0 < a) :
    price (a^2) ∘ equiv ha =ᵐ[metricEndVolume a a]
      fun y => a^2 * y.1^(-(5:ℝ)) := by
  filter_upwards [ae_box ha] with y m
  have r : a < y.1 := m.1
  have k : (equiv ha y).1 = discRoot a y.1 := radial_apply ha r
  rw [Function.comp_apply,price,k,ALE.to_from_rad ha r,Real.rpow_neg (ha.trans r).le,
    show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]

theorem price_int (ha : 0 < a) : Integrable (price (a^2)) fixed ∧
    (∫ y, price (a^2) y ∂fixed) = Real.pi^2 * a := by
  have e := price_eq ha
  rw [endVolume_eq ha le_rfl] at e
  rw [← mapped ha,integrable_map_equiv,integral_map_equiv,endVolume_eq ha le_rfl]
  refine ⟨((radial_power_integrable ha (by norm_num : 4 < (5:ℝ))).const_mul _).congr e.symm,?_⟩
  simp only [Function.comp_def] at e
  rw [integral_congr_ae e,integral_const_mul,radial_power_integral ha (by norm_num : 4 < (5:ℝ))]
  rw [show (4:ℝ)-5 = -1 by norm_num,Real.rpow_neg ha.le,Real.rpow_one]
  norm_num
  field_simp

theorem price_mono {b₁ b₂ : ℝ} (h : 0 < b₁) (e : b₁ ≤ b) (k : b ≤ b₂) (y : EulerShell) :
    price b y ≤ b₂/b₁ * price b₁ y := by
  have u := ALE.rad_pos h y.1
  unfold price
  rw [← mul_div_assoc,div_mul_cancel₀ _ h.ne']
  have v := (h.trans_le e).trans_le k
  unfold rad
  gcongr

end Ricci5.VolumeRead
