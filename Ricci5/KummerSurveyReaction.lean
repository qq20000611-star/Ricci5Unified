import Ricci5.KummerSurveyPulse

/-! # Vanishing of the normalized forcing in every interior chart -/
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

theorem pulse_small (d : Scene L c n) (j : J) :
    Tendsto (fun i => g i*δ i^2 * component (pulse w.toArchive i) j (coord σ δ X z i)) p (𝓝 0) := by
  obtain ⟨Q,h⟩ := Optics.pick w.toArchive (σ:=fun i => (coord σ δ X z i).1)
    (X:=fun i => (coord σ δ X z i).2) a₀.valid
  have u := a₀.radius
  let D := shrink L * Outer.radius 0 z
  have k : 0 < D := mul_pos (shrink_pos L) u
  have v := ultra_bdd (p:=p) (d:=fun i => g i*price (L:=L) (c:=c) σ δ X z i)
    (M:=B / Outer.radius 0 z) (by
      filter_upwards [a₀.valid,a₀.cost] with i q f
      rw [abs_mul,abs_of_pos (show 0 < price (L:=L) (c:=c) σ δ X z i from q.positive c)]
      exact (le_div_iff₀ u).mpr f)
  have t := (v.div_const (D^2)).mul (pulse_center w d Q j)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [a₀.valid,a₀.distance,h] with i q r b
  have l : (Q i).radius = δ i*D := by
    rw [Probe.radius,b.2,span,r]; unfold D; ring
  have a : (Q i).gain c = (price (L:=L) (c:=c) σ δ X z i)⁻¹ := by
    rw [Probe.gain,b.1,b.2]; rfl
  have s : 0 < price (L:=L) (c:=c) σ δ X z i := q.positive c
  rw [l,a,b.1,b.2,Prod.mk.eta]
  field_simp

end Point

end Ricci5.Survey
