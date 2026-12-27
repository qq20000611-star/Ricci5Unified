import Ricci5.KummerMicroscopeOscillation

/-! # Uniform separation between the transition radius and the phase scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

namespace Focus
variable (a b : Focus i)

theorem root_bound : Real.sqrt a.mass / a.extent ≤ 2 * L.price (1/2) 1 i.l := by
  have v := Setup.ref_pos a.mem i.small
  have u := Setup.power (e:=1) (d:=1/2) a.mem i.small (by norm_num)
    (L.easy_gap (by norm_num) (by norm_num))
  rw [Real.rpow_one,←Real.sqrt_eq_rpow] at u
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤2))
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ a.long.le
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt v.le,a.comparable.2]⟩

theorem mass_root : a.mass ≤ Real.sqrt a.mass :=
  Real.le_sqrt_of_sq_le (by nlinarith [a.small,a.positive])

theorem gain (h : 0 < r) (e : r ≤ Real.sqrt a.mass) :
    r/a.extent ≤ 2*L.price (1/2) 1 i.l ∧ r/a.size ≤ 2*L.price (1/2) 1 i.l := by
  have g := (div_le_div_of_nonneg_right e a.long.le).trans a.root_bound
  exact ⟨g,(div_le_div_of_nonneg_left h.le a.long a.less).trans g⟩

theorem relabel : a.spin = (a.mass^2 : ℝ) • a.face := by
  rw [a.square,face,Horizon.face,smul_inv_smul₀ a.band.pos.ne']

theorem normalized : (a.mass^2)⁻¹ • a.spin = a.face := by rw [a.square]; rfl

theorem relative (d : 0 < h) (w : distP a.pin b.pin ≤ h) (k : 2*h ≤ a.extent) (j : Fin 3) :
    |((a.mass^2)⁻¹ • b.spin) j-a.face j| ≤ 4096*(h/a.extent)^L.p.α := by
  rw [←a.normalized,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos a.positive)),inv_mul_le_iff₀ (sq_pos_of_pos a.positive)]
  exact (a.variation b d w k j).trans_eq (by ring)

end Focus

end Ricci5.Microscope
