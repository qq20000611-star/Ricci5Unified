import Ricci5.KummerNeckTravel

/-! # The local bolt remains below the radius at every fixed punctured point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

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
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
variable {f : ∀ i, Focus (w.index i)}
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

variable (r₀ : 0 < Outer.radius 0 z)
  (s₀ : ∀ᶠ i in p, atTime (σ i) (δ i) z ∈ Icc 0 (w.index i).T)
include r₀ s₀

theorem clear : ∀ᶠ i in p,
    6*Mark.scale (Survey.axis w σ δ (center f) z i) ≤ ρ (Survey.coord σ δ (center f) z i).2 := by
  obtain ⟨C,u,v⟩ := k.close z
  have b := thin w (C:=2*C*6/Outer.radius 0 z) (by positivity)
  filter_upwards [b,v,s₀,k.age.pos,k.distance z,
    k.inner.eventually (ge_mem_nhds (show 0 < Outer.radius 0 z / 48 by positivity))]
      with i d g t h e m
  rw [e,spin]
  let f₁ := sample (f i) (σ i) (δ i) z t
  change 6*f₁.mass ≤ δ i*Outer.radius 0 z
  by_contra! q
  have a : 2*(C*δ i) ≤ f₁.extent := by
    apply le_trans _ (d f₁)
    rw [div_mul_eq_mul_div,le_div_iff₀ r₀]
    linarith [mul_lt_mul_of_pos_left q u]
  have l : f₁.mass/8 ≤ (f i).mass := (f₁.nearby _ (g t).symm a).1
  rw [div_le_div_iff₀ h (by norm_num : (0:ℝ)<48)] at m
  linarith

theorem valid : ∀ᶠ i in p, OuterPoint (w.index i) (atTime (σ i) (δ i) z)
    (shiftAt (center f i) (δ i) z) := by
  filter_upwards [k.clear r₀ s₀,s₀,k.age.pos,k.distance z] with i a m d h
  have u : 0 < ρ (Survey.coord σ δ (center f) z i).2 := h.symm ▸ mul_pos d r₀
  refine ⟨u,m,?_⟩
  change Mark.scale (Survey.axis w σ δ (center f) z i) ≤ ρ (Survey.coord σ δ (center f) z i).2
  linarith

end Stretch

end Ricci5.Neck
