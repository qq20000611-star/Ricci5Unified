import Ricci5.KummerJunctionMargins

/-! # Compactness of the two scale ratios for the displaced core -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

open BaseMetric (height lateral)
variable {A : ∀ i, Core (w.index i)} {D : Core a}

variable (A : ∀ i, Core (w.index i))

theorem ratio (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    ∃ t > 0, Tendsto (fun i => (A i).mass / (visit (A i) h).mass) p (𝓝 t) := by
  obtain ⟨t,b,l⟩ := ultra_compact (p:=p) (u:=fun i => (A i).mass / (visit (A i) h).mass)
    (isCompact_Icc (a:=1/8) (b:=8)) (by
      filter_upwards [sizes A h d] with i y
      exact ⟨(le_div_iff₀ (visit _ h).positive).mpr (by linarith [y.2.1]),
        (div_le_iff₀ (visit _ h).positive).mpr (by linarith [y.1])⟩)
  exact ⟨t,lt_of_lt_of_le (by norm_num) b.1,l⟩

def multiplier (c : ℝ) (D : Core a) (h : z ∈ slab 1) :=
  D.gain c / SpanGauge.price c (visit D h) (visit D h).mass

theorem cost (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    ∃ t, Tendsto (fun i => multiplier c (A i) h) p (𝓝 t) := by
  refine ⟨_,ultra_bdd (M:=8*2^(c+1)) ?_⟩
  filter_upwards [sizes A h d] with i y
  have a := (A i).positive
  have b := (A i).clock_pos
  have k := (visit (A i) h).positive
  have u := (visit (A i) h).pos
  have q := Real.rpow_le_rpow u.le y.2.2 e
  rw [Real.mul_rpow (by norm_num) b.le] at q
  rw [multiplier,Core.gain,SpanGauge.price,abs_of_pos (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left q a.le,mul_le_mul_of_nonneg_right
    (show (A i).mass ≤ 8*(visit (A i) h).mass by linarith [y.1])
    (show 0 ≤ 2^(c+1) * (A i).clockSize^(c+1) by positivity)]

end Ricci5.Junction
