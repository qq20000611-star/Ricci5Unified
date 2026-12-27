import Ricci5.KummerSurveyAccess

/-! # Compactness and growth in normalized variables -/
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
variable {B : ℝ}
namespace Point
variable (a₀ : Point w σ δ g X z B)
include a₀

theorem control (m : Timed p 1 (time w.toArchive) (fun i => origin (σ i) (δ i) z) δ (Puncture.mark z))
    (j : J) : Puncture.Bound p L.p.α (value w σ δ g X j) z := by
  have a := Optics.exterior w.toArchive m one_pos a₀.exterior false j
  have k : JetBound p 1 L.p.α (Puncture.localize (value w σ δ g X j) z) (Puncture.mark z) := by
    apply JetBound.congr a
    filter_upwards with y
    rw [Puncture.localize,value,translate]
    change (1*g y.1)*_ = g y.1*_
    rw [one_mul]; rfl
  exact k.envelope

theorem growth (j : J) :
    ∀ᶠ l in p, Puncture.Bounds (value w σ δ g X j l) z ((shrink L ^ 2)⁻¹ * B) := by
  filter_upwards [a₀.valid,a₀.distance,a₀.cost,a₀.interior] with i h d v t
  have u := Reading.measured (CapLens.covers e _) (w.estimate i) (w.reply i).regular
    (w.data i) h j
  have l := Outside.smooth (w.reply i).regular h.regular h.time j
  have q := Survey.measure u h.admits (h.positive c) l
  rw [span,d] at q
  exact charge (F:=w.exterior j i) (t:=σ i) (r:=δ i) (x:=X i) a₀.radius
    (shrink_pos L) ((min_le_left _ _).trans (by norm_num : (1:ℝ)/32 ≤ 1)) v t l q

end Point

end Ricci5.Survey
