import Ricci5.KummerMicroscopeNear

/-! # Two-point Hölder estimates measured at either center -/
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

theorem variation_past (e : b.pin.1 ≤ a.pin.1) (k : Close a.pin b.pin a.extent)
    (w : 0 < h) (g : distP a.pin b.pin ≤ h) (j : Fin 3) :
    |b.spin j-a.spin j| ≤ 32*a.mass^2 * (h/a.extent)^L.p.α := by
  have x : a.pin ∈ cyl L.slab a.pin (2*a.extent) :=
    cyl_self (Setup.mem a.mem) (by linarith [a.long])
  have f := ((a.full j).value (p:=L.slab) a.long (by positivity) (rect_cyl _ _ _)
    (Setup.field_regular i.phase j).1).osc x (a.past b e k) w g
  rw [a.eval,b.eval,Real.div_rpow w.le a.long.le]
  change _ ≤ 2*(16*a.mass^2)*a.extent^(0-L.p.α)*h^L.p.α at f
  rw [zero_sub,Real.rpow_neg a.long.le] at f
  exact f.trans_eq (by ring)

theorem variation (w : 0 < h) (g : distP a.pin b.pin ≤ h)
    (d : 2*h ≤ a.extent) (j : Fin 3) :
    |b.spin j-a.spin j| ≤ 4096*a.mass^2 * (h/a.extent)^L.p.α := by
  have k := (close_dist _ _).inc g
  have v : h ≤ a.extent := by linarith
  rcases le_total b.pin.1 a.pin.1 with e|e
  · exact (a.variation_past b e (k.inc v) w g j).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a.mass])
        (Real.rpow_nonneg (div_nonneg w.le a.long.le) _))
  have q := (a.comparable_extent b k v).1
  have m := (a.nearby b k d).2
  rw [abs_sub_comm]
  refine (b.variation_past a e (k.symm.inc (by linarith)) w
    ((distP_comm _ _).trans_le g) j).trans ?_
  have l : h/b.extent ≤ 2 * (h/a.extent) := by
    rw [←mul_div_assoc,div_le_div_iff₀ b.long a.long]
    nlinarith
  have u := Real.rpow_le_rpow (div_nonneg w.le b.long.le) l L.p.holder.pos.le
  rw [Real.mul_rpow (by norm_num) (div_nonneg w.le a.long.le)] at u
  have f : (2:ℝ)^L.p.α ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) L.p.holder.lt.le
  have y := u.trans (mul_le_mul_of_nonneg_right f
    (Real.rpow_nonneg (div_nonneg w.le a.long.le) _))
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 32*b.mass^2)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ b.positive.le m 2])
    (Real.rpow_nonneg (div_nonneg w.le a.long.le) _)

end Focus

end Ricci5.Microscope
