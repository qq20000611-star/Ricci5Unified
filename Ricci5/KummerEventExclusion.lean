import Ricci5.KummerEventModel

/-! # Excluding both remaining-time models by the terminal sampling conditions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Event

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
open Survey
variable {l : ℝ}
variable (w : Batch (L:=L) e p n) (h : Scene L c n)
local notation "xs" => (fun _ : ℕ => axisPt L.z)
local notation "ts" => (fun _ : ℕ => duration L)
local notation "ls" => (fun i => Stage.last (Stage.Archive.index w.toArchive i))

theorem last : EndScale w ls 1 :=
  ⟨Eventually.of_forall fun i => (w.index i).positive,(tendsto_nhdsWithin_iff.mp w.last).1,
   tendsto_const_nhds.congr' (Eventually.of_forall fun i => (div_self (w.index i).positive.ne').symm)⟩

include h

theorem ultimate (j : J) :
    Puncture.Excluded p L.p.α (-1) (Survey.value w ts ls (fun i => gain c (ls i)) xs j) := by
  have u := (last w).model h j
  rw [one_pow] at u
  exact w.excluded j (fun i => gain c (ls i)) h.high u

theorem intermediate (k : EndScale w δ 0) (j : J) :
    Puncture.Excluded p L.p.α 0 (Survey.value w ts δ (fun i => gain c (δ i)) xs j) := by
  have u := k.model h j
  rw [zero_pow (by decide : 2 ≠ 0),neg_zero] at u
  exact .middle rfl u h.low h.high

end Ricci5.Event
