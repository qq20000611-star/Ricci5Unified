import Ricci5.KummerA2Rates

/-! # Hölder control including the stronger time estimate one degree below the top -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def parCost (p : ℝ) := 6 * modulus p 1
def timeCost (p : ℝ) := 2 * modulus p 2

variable {B p C h : ℝ} {S : Set E} {u : Family} {w : Word} {z y : Y}

theorem sum_pair (d : 0 < B) (a : 0 < p) (k : p < 1) (c : 0 ≤ C)
    (v : Coherent u) (s : Converges B u w) (e : RateOn S u w p C)
    (l : ∀ i, RateOn S u (some i::w) (p-1) C) (t : RateOn S u (none::w) (p-2) C)
    (x : ∀ v, ‖v-z.2‖ ≤ 6*h → v ∈ S) (j : Near z y h) (r : 0 < h) :
    |total B u w y - total B u w z| ≤ parCost p * C * h^p := by
  rw [parCost,show 6*modulus p 1 * C * h^p = 6*C * (modulus p 1 * h^p) by ring]
  apply total_osc d a k (by positivity) r s _ (fun b g => space_time_rate c v l t x j r g)
  intro b g _
  apply (e.pair g (x _ (by simp; positivity)) (x _ (j.space.trans (by linarith)))).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sum_time (d : 0 < B) (a : 0 < p) (k : p < 2) (c : 0 ≤ C)
    (v : Coherent u) (s : Converges B u w) (e : RateOn S u w p C)
    (t : RateOn S u (none::w) (p-2) C)
    (x : z.2 ∈ S) (j : Near z y h) (r : 0 < h) (xy : y.2 = z.2) :
    |total B u w y - total B u w z| ≤ timeCost p * C * h^p := by
  rw [timeCost,show 2*modulus p 2 * C * h^p = 2*C * (modulus p 2 * h^p) by ring]
  apply total_osc d a k (by positivity) r s (fun b g _ => e.pair g x (xy.symm ▸ x))
  intro b g
  have j₀ := time_rate c v t x j xy (r.trans g)
  rw [Real.rpow_two]
  have := r.trans g
  nlinarith [show 0 ≤ C * b^(p-2) * h^2 by positivity]

end Ricci5.Kummer.AxisHeat
