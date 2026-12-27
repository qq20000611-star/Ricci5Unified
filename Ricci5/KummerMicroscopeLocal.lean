import Ricci5.KummerMicroscopeSlow

/-! # Oscillation of the period vector in a two-sided enlarged box -/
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

theorem box_osc (d : Focus i) (f : Close a.pin b.pin R) (g : Close a.pin d.pin R)
    (w : 16*R ≤ a.extent) (e : 0 < h) (k : distP b.pin d.pin ≤ h) (j : Fin 3) :
    |((a.mass^2)⁻¹ • d.spin) j-((a.mass^2)⁻¹ • b.spin) j| ≤ 524288*(h/a.extent)^L.p.α := by
  have x := f.nn
  have q := (a.comparable_extent b f (by linarith)).1
  have m := (a.nearby b f (by linarith)).2
  have u := a.long
  have small : distP b.pin d.pin ≤ min h (b.extent/2) :=
    le_min k (by linarith [(f.symm.join g).dist])
  have v := b.long
  have t := b.variation d (lt_min e (half_pos v)) small
    (by linarith [min_le_right h (b.extent/2)]) j
  have l : min h (b.extent/2) / b.extent ≤ 2*(h/a.extent) := by
    rw [←mul_div_assoc,div_le_div_iff₀ v u]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left h (b.extent/2)) u.le]
  have y := Real.rpow_le_rpow (div_nonneg (le_min e.le (half_pos v).le) v.le)
    l L.p.holder.pos.le
  rw [Real.mul_rpow (by norm_num) (div_nonneg e.le u.le)] at y
  have o : (2:ℝ)^L.p.α ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) L.p.holder.lt.le
  have y' := y.trans (mul_le_mul_of_nonneg_right o (Real.rpow_nonneg (div_nonneg e.le u.le) _))
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos a.positive)),inv_mul_le_iff₀ (sq_pos_of_pos a.positive)]
  refine t.trans ((mul_le_mul_of_nonneg_left y' (by positivity : 0 ≤ 4096*b.mass^2)).trans ?_)
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ b.positive.le m 2])
    (Real.rpow_nonneg (div_nonneg e.le u.le) _)

end Focus

end Ricci5.Microscope
