import Ricci5.KummerSpanGaugeTotal

/-! # Uniform annular estimates on all charts, times, scales and components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.SpanGauge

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
open Rescaling (Anchor Profile mass clock Estimate centerAt)
open CapScale (dilate)
open Heart (scale)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}
variable {Q : ℕ → C2}

def Budget (c : ℝ) (a : Stage L) (U : Tensor) (M : ℝ) :=
  ∀ (f : Focus a) r q, Range f r q → ∀ i₀ d₀ j, amount c U f r q i₀ d₀ j ≤ M

theorem uniform (w : Batch (L:=L) e p n) :
    ∃ M > 0, ∀ᶠ i in p, Budget c (w.index i) (w.U i) M := by
  classical
  let bad (i m : ℕ) (f : Focus (w.index i)) (r : ℝ) (q : C2) :=
    Range f r q ∧ ∃ i₀ d₀ j, (m:ℝ)+1 < amount c (w.U i) f r q i₀ d₀ j
  by_contra h
  have u (m : ℕ) : ∀ᶠ i in p, ∃ f r q, bad i m f r q := by
    have l : ¬∀ᶠ i in p, Budget c (w.index i) (w.U i) (m+1) :=
      fun k => h ⟨_,by positivity,k⟩
    filter_upwards [Ultrafilter.eventually_not.mpr l] with i v
    unfold Budget at v
    push Not at v
    exact v
  obtain ⟨m,r,k⟩ := Averaging.diagonal (Averaging.escapes w.small) u
  have sel (i : ℕ) : ∃ f R q, (∃ F D x, bad i (m i) F D x) → bad i (m i) f R q := by
    by_cases g : ∃ F D x, bad i (m i) F D x
    · obtain ⟨F,D,x,a⟩ := g
      exact ⟨F,D,x,fun _ => a⟩
    exact ⟨⟨0,0,le_rfl,(w.index i).cut.pos.le⟩,0,0,fun r => (g r).elim⟩
  choose f R Q a using sel
  have d := k.mono fun i l => a i l
  have l : Family w f R Q := ⟨d.mono (fun _ y => y.1)⟩
  obtain ⟨i₀,e₀⟩ := (Ultrafilter.eventually_exists_iff (f:=p) (P:=fun i₀ i =>
    ∃ d₀ j, (m i:ℝ)+1 < amount c (w.U i) (f i) (R i) (Q i) i₀ d₀ j)).mp
    (d.mono fun _ v => v.2)
  obtain ⟨d₀,e₁⟩ := (Ultrafilter.eventually_exists_iff (f:=p) (P:=fun d₀ i =>
    ∃ j, (m i:ℝ)+1 < amount c (w.U i) (f i) (R i) (Q i) i₀ d₀ j)).mp e₀
  obtain ⟨j,e₂⟩ := (Ultrafilter.eventually_exists_iff (f:=p) (P:=fun j i =>
    (m i:ℝ)+1 < amount c (w.U i) (f i) (R i) (Q i) i₀ d₀ j)).mp e₁
  obtain ⟨M,h₀⟩ := l.controlled i₀ d₀ j
  obtain ⟨i,b,g,y⟩ := (e₂.and (h₀.and ((tendsto_natCast_atTop_atTop.comp r).eventually
    (eventually_ge_atTop M)))).exists
  change M ≤ (m i:ℝ) at y
  linarith

end Ricci5.SpanGauge
