import Ricci5.KummerVoyageEndpoints

/-! # A path seeing the terminal event has vanishing normalized values -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
namespace Touch
variable (k : Touch w σ g X δ r l)
include k

theorem amplitude : ∃ t, Tendsto (fun i => g i / Event.gain c (δ i)) p (𝓝 t) := by
  obtain ⟨t,h⟩ := k.toPath.ratio k.pos (fun i => le_add_of_nonneg_left (k.slow i).le)
  have a := k.ratio
  refine ⟨_,(h.mul (a.div (a.rpow_const (Or.inl k.positive.ne'))
    (Real.rpow_pos_of_pos k.positive (c+1)).ne')).congr' ?_⟩
  filter_upwards with i
  have v := k.pos i
  have u := k.scale i
  have m := Real.rpow_pos_of_pos v (c+1)
  have n := Real.rpow_pos_of_pos u (c+1)
  rw [Pi.div_apply,Real.div_rpow v.le u.le,Event.gain]
  field_simp

theorem eliminate (h : ∀ j, Puncture.Excluded p L.p.α (-l^2)
    (Survey.value w (fun _ => duration L) δ (fun i => Event.gain c (δ i))
      (fun _ => axisPt L.z) j)) :
    Vanish w σ g X := by
  obtain ⟨Z,z,v,a,m⟩ := k.evaluate
  obtain ⟨_,r₀⟩ := k.amplitude
  intro j
  have q := r₀.mul ((h j).zero L.p.holder a v)
  rw [mul_zero,tendsto_zero_iff_norm_tendsto_zero] at q
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply q.congr'
  filter_upwards with i
  have r : 0 < Event.gain c (δ i) :=
    div_pos (k.scale i) (Real.rpow_pos_of_pos (k.scale i) _)
  change ‖g i / Event.gain c (δ i) * (Event.gain c (δ i) *
    w.exterior j i (Outside.magnify L.z (duration L) (δ i) (Z i)))‖ = _
  rw [←mul_assoc,div_mul_cancel₀ _ r.ne',Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_mul (g i),m i j]

end Touch

end Ricci5.Voyage
