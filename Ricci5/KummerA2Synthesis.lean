import Ricci5.KummerA2Series

/-! # Termwise differentiation and Hölder synthesis in any coordinate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {B p k C h : ℝ} {u : Family} {w : Word} {z y : Y} {i : Dir}

def Converges (B : ℝ) (u : Family) (w : Word) :=
  ∀ z : Y, Summable (fun n => u (scale B n) w z)

def Coherent (u : Family) := ∀ b, 0 < b → ∀ w i, Along i (u b w) (u b (i::w))

theorem heat_coherent {F : Field} (f : Data F) : Coherent (heatPart F) :=
  fun _ p => piece_derivative p f

theorem Converges.lim (s : Converges B u w) (z : Y) :
    Tendsto (fun n => low B u n w z) atTop (𝓝 (total B u w z)) :=
  (s z).hasSum.tendsto_sum_nat

theorem series_along (d : 0 < B) (j : Coherent u) (s : Converges B u w)
    (e : Rate u (i::w) p C) (a : 0 < p) :
    Along i (total B u w) (total B u (i::w)) := by
  intro z
  have l := hasDerivAt_tsum
    (g:=fun n t => u (scale B n) w (line z (dir i) t))
    (g':=fun n t => u (scale B n) (i::w) (line z (dir i) t))
    ((geo_summable d a).mul_left C)
    (fun n t => (j _ (scale_pos d n) w i).at_line z t)
    (fun n t => by rw [Real.norm_eq_abs]; exact e _ (scale_pos d n) _)
    (y₀:=(0:ℝ)) (by simpa only [line_zero] using! s z) 0
  simpa only [line_zero,total] using! l

theorem total_osc (d : 0 < B) (a : 0 < p) (j : p < k) (c : 0 ≤ C) (r : 0 < h)
    (s : Converges B u w)
    (near : ∀ b, 0 < b → b ≤ h → |u b w y - u b w z| ≤ C * b^p)
    (far : ∀ b, h < b → |u b w y - u b w z| ≤ C * (h^k * b^(p-k))) :
    |total B u w y - total B u w z| ≤ C * (modulus p k * h^p) := by
  unfold total
  rw [←(s y).tsum_sub (s z)]
  apply abs_series
  apply cost_sum (f:=fun b => u b w y - u b w z) d c _ (crossing_sum d a j r)
  intro b g
  unfold crossing fine coarse
  split
  · rename_i v
    simpa only [mul_zero,add_zero] using near b g v
  · rename_i v
    rw [zero_add,neg_sub]
    exact far b (lt_of_not_ge v)

end Ricci5.Kummer.AxisHeat
