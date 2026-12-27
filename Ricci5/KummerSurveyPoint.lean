import Ricci5.KummerSurveyGrowth

/-! # A radial point with a normalized observation cost -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Survey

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
variable (w : Batch (L:=L) e p n) (σ δ g : ℕ → ℝ) (X : ℕ → E) (z : Y)

def coord (l : ℕ) := (zoom (σ l) (δ l) (X l)).act z
def value (j : J) (l : ℕ) := inspect (g l) (σ l) (δ l) (X l) (w.exterior j l)
def axis (l : ℕ) := (w.index l).path (coord σ δ X z l).1 (project (coord σ δ X z l).2).2
def symbol (l : ℕ) := Horizon.packet fits (axis w σ δ X z l)
  (origin (σ l) (δ l) z) (δ l) (X l) (Puncture.mark z)
def price {L : Setup} {c : ℝ} (l : ℕ) := weight L c (coord σ δ X z l).1 (coord σ δ X z l).2

structure Point (B : ℝ) : Prop where
  radius : 0 < Outer.radius 0 z
  scale : ∀ᶠ l in p, 0 < δ l
  interior : ∀ᶠ l in p, (coord σ δ X z l).1 ∈ Ioo 0 (w.index l).T
  distance : ∀ᶠ l in p, ρ (coord σ δ X z l).2 = δ l * Outer.radius 0 z
  clear : ∀ᶠ l in p, 6*Mark.scale (axis w σ δ X z l) ≤ ρ (coord σ δ X z l).2
  cost : ∀ᶠ l in p, |g l| * price (L:=L) (c:=c) σ δ X z l * Outer.radius 0 z ≤ B

end Ricci5.Survey
