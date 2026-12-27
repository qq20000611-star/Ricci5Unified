import Ricci5.KummerOutsideDisjoint

/-! # A single shrinking cutoff valid for every phase and every truncation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

variable {v₀ : Modes n}

open Kummer.Main Main.Setup Terminal AxialFamily
variable {g₀ : Setup} {l : ℝ} {H : Triple}

def width (d : Setup) (l : ℝ) := Real.sqrt (32*|d.price 1 0 l| + l)
def duration (d : Setup) := d.p.T - d.b
omit [FlatShape] in
theorem duration_pos (d : Setup) : 0 < duration d := sub_pos.mpr d.time

omit [FlatShape] in
theorem width_pos (d : Setup) (k : 0 < l) : 0 < width d l := by unfold width; positivity

omit [FlatShape] in
theorem width_zero (d : Setup) : Tendsto (width d) (𝓝[>] 0) (𝓝 0) := by
  have e : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using! (((d.price_zero zero_lt_one 0).abs.const_mul 32).add e).sqrt

theorem width_fits (d : Setup) : ∀ᶠ l in 𝓝[>] 0, Fits (width d l) :=
  ((tendsto_nhdsWithin_iff.mpr ⟨width_zero d,
    eventually_mem_nhdsWithin.mono fun _ m => width_pos d m⟩) :
    Tendsto (width d) (𝓝[>] 0) (𝓝[>] 0)).eventually fits

omit [FlatShape] in
theorem wide (k : 0 < l) (d : Cut g₀.slab T) (u : H ∈ g₀.ball l) (t : ℝ) (y : Circle) :
    16 * Mark.scale (family g₀ T l H t y) ≤ (width g₀ l)^2 := by
  let p : Point := (stamp g₀.slab T t,(y:ℂ).arg)
  have m : p ∈ g₀.domain := stamp_mem d t
  have q := unweighted m k (d:=1) zero_le_one
  rw [Real.rpow_one] at q
  have e : Mark.scale (family g₀ T l H t y) ≤ 2*g₀.ref l p := (comparable m k u).2
  rw [width,Real.sq_sqrt (by positivity)]
  linarith [le_abs_self (g₀.price 1 0 l)]

end Ricci5.Outside
