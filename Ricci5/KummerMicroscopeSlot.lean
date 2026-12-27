import Ricci5.KummerMicroscopeOrders

/-! # Scale invariant bounds for the differentiated period -/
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

variable {N : ℕ} {s₀ : Slot} (e₀ : HasOrder s₀ N)

def charge (N : ℕ) := a.extent^N/a.mass^2
def entry (s₀ : Slot) (j : Fin 3) := L.field i.l i.H j s₀ a.pin

theorem positive_charge (N : ℕ) : 0 < a.charge N :=
  div_pos (pow_pos a.long _) (sq_pos_of_pos a.positive)

include e₀
theorem expense (f : Close a.pin b.pin R) (d : 16*R ≤ a.extent) :
    a.charge N * (32*b.mass^2 * b.extent^(0-(N:ℝ))) ≤ 8192 := by
  have q := f.nn
  have j := e₀.power b.long a.long (a.comparable_extent b f (by linarith)).1
  have k := pow_le_pow_left₀ b.positive.le (a.nearby b f (by linarith)).2 2
  rw [charge,zero_sub,Real.rpow_neg b.long.le,Real.rpow_natCast]
  have s := a.positive
  have r := b.long
  field_simp
  nlinarith only [mul_le_mul j k (sq_nonneg b.mass) (by positivity : 0 ≤ 4*b.extent^N)]

theorem size_slot (f : Close a.pin b.pin R) (d : 16*R ≤ a.extent) (j : Fin 3) :
    |a.charge N * b.entry s₀ j| ≤ 8192 := by
  rw [abs_mul,abs_of_pos (a.positive_charge N)]
  exact (mul_le_mul_of_nonneg_left ((e₀.estimate b j).sup b.pin
    (cyl_self (Setup.mem b.mem) (by linarith [b.long]))) (a.positive_charge N).le).trans
      (a.expense b e₀ f d)

theorem cost_slot (f : Close a.pin b.pin R) (d : 16*R ≤ a.extent) (j : Fin 3)
    (v : Focus i) (k : Close a.pin v.pin R) (x₀ : v.pin.1 ≤ b.pin.1)
    (u : 0 < h) (l : distP b.pin v.pin ≤ h) :
    |a.charge N * v.entry s₀ j - a.charge N * b.entry s₀ j| ≤
      16384*(h/a.extent)^L.p.α := by
  have t := (a.comparable_extent b f (by linarith [f.nn])).1
  have e := (e₀.estimate b j).osc
    (cyl_self (Setup.mem b.mem) (by linarith [b.long]))
    (b.past v x₀ ((f.symm.join k).inc (by linarith [f.nn]))) u l
  rw [Real.rpow_sub b.long,←mul_div_assoc,div_mul_eq_mul_div,mul_div_assoc (32*b.mass^2*_ ),←Real.div_rpow u.le b.long.le] at e
  rw [←mul_sub,abs_mul,abs_of_pos (a.positive_charge N)]
  refine (mul_le_mul_of_nonneg_left e (a.positive_charge _).le).trans ?_
  rw [←mul_assoc]
  have m : h/b.extent ≤ 2*(h/a.extent) := by
    rw [←mul_div_assoc,div_le_div_iff₀ b.long a.long]
    nlinarith
  have p := Real.rpow_le_rpow (div_nonneg u.le b.long.le) m L.p.holder.pos.le
  rw [Real.mul_rpow (by norm_num) (div_nonneg u.le a.long.le)] at p
  have o : (2:ℝ)^L.p.α ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) L.p.holder.lt.le
  have w := p.trans (mul_le_mul_of_nonneg_right o (Real.rpow_nonneg (div_nonneg u.le a.long.le) _))
  refine (mul_le_mul (a.expense b e₀ f d) w (Real.rpow_nonneg (div_nonneg u.le b.long.le) _)
    (by norm_num)).trans_eq ?_
  ring

end Focus

end Ricci5.Microscope
