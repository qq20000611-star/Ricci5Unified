import Ricci5.KummerAxialRateLimit

/-! # Rescaled estimates across the initial slice and on the extension by zero -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

open Kummer.Main SpanGauge
open Microscope (sample Focus atTime angle)
open CapScale (dilate)
open Panel (Stage)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {A : Tensor}
    {f : Focus a} {i₀ : Tip} {d₀ : Bool}

open Upgrade Cylinder Heart
variable {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1} {T M t₀ : ℝ} {b : Bool}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f₀ : ∀ i, Focus (w.index i)}
    {V : ALE.Spin}

omit [FlatShape] in
theorem past_out (l : z.1 < 0) (s : ℝ) (j : J) :
    size s j (fun k => past (U k)) z = 0 := by
  have m : live (fun k => past (U k)) z = 0 := by ext k; simp [live,past,l.not_ge]
  have n : accel (fun k => past (U k)) z = 0 := by ext k; simp [accel,past_ds,past,l.not_ge]
  have r : velocity (fun k => past (U k)) z = 0 := by
    ext k
    rw [velocity,tempo_congr (past_before l)]
    simp [Puncture.tempo]
  simp [size,m,n,r]

theorem past_start (k : Run w σ f₀ V true T t)
    (s : ℝ) (j : J) (i₀ : Tip) (d₀ : Bool) (x : E) :
    size s j (ancient w σ f₀ true i₀ d₀) (0,x) = 0 := by
  let U := solution w σ f₀ i₀ d₀
  have h (j : J) (x : E) : past (U j) (0,x) = 0 := by simp [past,U,k.trace rfl]
  have m : live (fun j => past (U j)) (0,x) = 0 := funext fun j => h j x
  have n : accel (fun j => past (U j)) (0,x) = 0 :=
    funext fun j => ds_zero (ds_zero (h j) 0) 0 x
  have r : velocity (fun j => past (U j)) (0,x) = 0 := by
    funext l
    have u := (k.second rfl x i₀ d₀ l).smooth.self_of_nhdsWithin (by norm_num [slab])
    exact (join u (k.trace rfl _ _ l x) (k.vanish_rate rfl _ _ l x)).deriv
  change size s j (fun j => past (U j)) _ = _
  simp [size,m,n,r]

omit [FlatShape] in
theorem past_pos (l : 0 < z.1) (s : ℝ) (j : J) :
    size s j (fun k => past (U k)) z = size s j U z := by
  unfold size velocity accel live
  simp only [past_ds,tempo_congr (past_after l),past,ite_eq_left l.le]

end Ricci5.AxialRate
