import Ricci5.KummerJunctionTerminal

/-! # A bounded ratio cannot collapse at a displaced exterior probe -/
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
open Kummer.Terminal Terminal.Mirror
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

variable (k : Path w σ g X)
include k

theorem short (h : Tendsto (fun i => rad X i / (k.focus i).mass) p (𝓝 r)) :
    ∀ᶠ i in p, 4*rad X i ≤ (k.focus i).extent := by
  have a := h.mul (Grid.inner k.focus w.small)
  rw [mul_zero] at a
  filter_upwards [a.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i m
  rw [←mul_div_assoc,div_mul_cancel₀ _ (k.focus i).positive.ne',div_le_iff₀ (k.focus i).long] at m
  linarith

theorem lower (h : Tendsto (fun i => rad X i / (k.focus i).mass) p (𝓝 r))
    (f : ∀ i, Focus (w.index i))
    (g : ∀ i, (f i).mass ≤ 2*rad X i)
    (l : ∀ i, ∃ s, Close (f i).pin (k.focus i).pin s ∧ s ≤ 2*rad X i) : 0 < r := by
  refine lt_of_lt_of_le (by norm_num : (0:ℝ)<1/16) (ge_of_tendsto h ?_)
  filter_upwards [short k h] with i m
  obtain ⟨s,a,b⟩ := l i
  have u := ((k.focus i).nearby (f i) a.symm (by linarith)).1
  rw [le_div_iff₀ (k.focus i).positive]
  linarith [g i]

theorem vanishes (d : Scene L c n) (f : ∀ i, Focus (w.index i))
    (g₀ : ∀ i, (f i).mass ≤ 2*rad X i)
    (l : ∀ i, ∃ s, Close (f i).pin (k.focus i).pin s ∧ s ≤ 2*rad X i) :
    Vanish w σ g X := by
  rcases Microscope.split_scales p (rad X) (Heart.scale k.focus)
    (Eventually.of_forall k.pos) (Eventually.of_forall fun i => (k.focus i).positive)
    with a|⟨_,_,h⟩
  · exact k.outside d a
  exact close k h (lower k h f g₀ l)

end Ricci5.Junction
