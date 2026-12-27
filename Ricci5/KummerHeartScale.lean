import Ricci5.KummerVoyageStretch

/-! # Rescaling with the central Eguchi–Hanson radius -/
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

def scale (f : ∀ i, Focus (A i)) (i : ℕ) := (f i).mass
def base (f : ∀ i, Focus (A i)) (i : ℕ) := (f i).u
def gain (c : ℝ) (f : ∀ i, Focus (A i)) (i : ℕ) := (f i).mass / (f i).size^(c+1)

structure Stamp (w : Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i))
    (v : Spin) (z : Y) : Prop where
  timed : Timed p 1 (time w.toArchive) σ (scale f) z
  delay : ∃ C, ∀ᶠ i in p, |σ i - (f i).t| ≤ C * (scale f i)^2
  direction : v ∈ Mark.directions
  central : Tendsto (fun i => (f i).face) p (𝓝 v)

theorem positive (i : ℕ) : 0 < scale F₀ i := (F₀ i).positive

theorem small (w : Batch (L:=L) e p n) (f : ∀ i, Focus (w.index i)) :
    Tendsto (scale f) p (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun i => (f i).positive.le) _ (Grid.inner f w.small)
  filter_upwards with i
  exact le_div_self (f i).positive.le (f i).long (by linarith [(f i).short])

theorem good (f : ∀ i, Focus (A i)) (c : ℝ) (i : ℕ) : 0 < gain c f i :=
  div_pos (f i).positive (Real.rpow_pos_of_pos (f i).pos _)

theorem normalized {a₀ : Stage L} (a : Focus a₀) (t : ℝ) (z : Y) :
    Mark.scale (phase a t a.mass z) = Mark.scale (actual a t a.mass z) / a.mass := by
  change Mark.scale ((a.mass^2)⁻¹ • actual a t a.mass z) = _
  rw [←inv_pow,Mark.scale_rescale _ (inv_pos.mpr a.positive),inv_mul_eq_div]

end Ricci5.Heart
