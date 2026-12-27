import Ricci5.KummerHeartEquation

/-! # Removal of the three contributions to the forcing -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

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
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

namespace Stamp
variable (m : Stamp w σ f v z)
include m

omit m in
theorem pulse_zero (i₀ : Tip) (d₀ : Bool) :
    ∀ᶠ i in p, Reframe.record (scale f i) i₀ d₀ (rhs w.toArchive i)
      (atTime (σ i) (scale f i) z) (angle (base f i) (scale f i) z) (lateral z.2) =
      Reframe.record (scale f i) i₀ d₀ (w.F i)
      (atTime (σ i) (scale f i) z) (angle (base f i) (scale f i) z) (lateral z.2) +
      Reframe.record (scale f i) i₀ d₀ (Optics.feedback w.toArchive i)
      (atTime (σ i) (scale f i) z) (angle (base f i) (scale f i) z) (lateral z.2) := by
  filter_upwards [entry w f (lateral z.2)] with i h
  simp only [Reframe.record,Reframe.plate,rhs,pulse,Pi.add_apply,Stage.pulse,
    Outside.zero_at (Outside.width_pos L (w.index i).small) h.1 h.2,add_zero,map_add]

theorem homogeneous (h : z.1 ∈ Ioo 0 1) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Tendsto (fun i => Horizon.eval (packet f σ z i₀ d₀ i)
      (fun l => field w σ f i₀ d₀ l i) j z) p (𝓝 0) := by
  have a := (m.source i₀ d₀ j).add (m.feedback i₀ d₀ j)
  rw [zero_add] at a
  apply a.congr'
  filter_upwards [m.equation h i₀ d₀ j,pulse_zero (w:=w) (f:=f) (σ:=σ) (z:=z) i₀ d₀] with i d u
  rw [d,u,Pi.add_apply,mul_add]

end Stamp

end Ricci5.Heart
