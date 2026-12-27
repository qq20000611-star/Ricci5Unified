import Ricci5.KummerA2RestRates
import Ricci5.KummerA2RestSeries

/-! # Pointwise summation with the zero inner tube removed -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def restSumCost (p : ℝ) := restCost * (geom p * (4:ℝ)^p)
theorem restSumCost_pos {p : ℝ} (a : 0 < p) : 0 < restSumCost p :=
  mul_pos restCost_pos (mul_pos (geom_pos a) (by positivity))

variable {r : Radius} {T a θ M p q t B : ℝ} {F : Field} {w : Word} {z : Y}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem restPoint (v : 0 < t) (x : r.ρ z.2 ≤ 4*t) (u : 0 < p)
    (s : rest r B F w = total B (remainder r F) w)
    (h : RateOn (r.band (4*t)) (remainder r F) w p (restCost*M*t^q)) :
    |rest r B F w z| ≤ restSumCost p * M * t^(q+p) := by
  have m := f.nn
  have c := restCost_pos
  rw [s]
  apply (fine_total d u (by positivity : 0 ≤ restCost*M*t^q) (by positivity : 0 < 4*t)
    (u:=remainder r F) (z:=z) (w:=w)
    (fun _ j => h _ j z x) (fun b j => rest_in
      (show 0 < b by linarith) f.rough.data (x.trans_lt j) w)).trans_eq
  rw [Real.mul_rpow (by norm_num) v.le,Real.rpow_add v,restSumCost]
  ring

theorem value (v : 0 < t) (x : r.ρ z.2 ≤ 4*t) :
    |rest r B F [] z| ≤ restSumCost 2 * M * t^(3+θ) := by
  have h := f.restPoint d v x (by norm_num : (0:ℝ)<2) (f.rest_empty d) (f.restValue v)
  rwa [show 1+θ+2=3+θ by ring] at h

theorem first (v : 0 < t) (x : r.ρ z.2 ≤ 4*t) (s : HasSpace w) (l : degree w = 1) :
    |rest r B F w z| ≤ restSumCost (1+a) * M * t^(2+θ) := by
  have j := f.restSpace v s (by omega)
  rw [order_pre (show degree w + 1 = 2 by omega)] at j
  have h := f.restPoint d v x f.exp.alpha.next (f.rest_eq d s (by omega)) j
  rwa [show 1+θ-a+(1+a)=2+θ by ring] at h

theorem secondBound (v : 0 < t) (x : r.ρ z.2 ≤ 4*t) (s : HasSpace w) (l : degree w = 2) :
    |rest r B F w z| ≤ restSumCost a * M * t^(1+θ) := by
  have j := f.restSpace v s (by omega)
  rw [order_eq l] at j
  have h := f.restPoint d v x f.exp.pos (f.rest_eq d s l.le) j
  rwa [sub_add_cancel] at h
end Weighted

end Ricci5.Kummer.AxisHeat
