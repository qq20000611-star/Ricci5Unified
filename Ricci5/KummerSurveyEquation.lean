import Ricci5.KummerSurveyDatum

/-! # Localizing the entire coupled equation away from feedback support -/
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

theorem equation (j : J) :
    ∀ᶠ i in p, Horizon.eval (symbol w σ δ X z i) (fun j => value w σ δ g X j i) j z =
      g i*δ i^2 * (component (w.F i) j (coord σ δ X z i) +
        component (pulse w.toArchive i) j (coord σ δ X z i)) := by
  filter_upwards [a₀.interior,a₀.valid,a₀.clear] with i a h b
  let y := coord σ δ X z i
  let s := w.index i
  let v := axis w σ δ X z i
  have f := s.valid.ready.band y.1 (project y.2).2
  have k : ∀ j, Smooth s.T (s.localMetric y.1 y.2 j) y :=
    Outside.smooth (BaseMetric.regular fits L.p.holder s.cut.pos (Frozen.constant f _ _))
      h.regular h.time
  refine (Survey.scale (U:=component (w.U i)) (W:=s.localMetric y.1 y.2)
    (t:=σ i) (r:=δ i) (x:=X i) (z:=z) a
    (Outside.smooth (w.reply i).regular h.regular h.time) k (g i) j).trans ?_
  change _ * s.law (w.U i) y.1 y.2 j = _
  have t := Outside.no_feedback (x:=y.2) (t:=y.1) fits f b
    (CapWrite.shifts s.path s.T patch (w.U i))
  have u := (w.reply i).law h.time h.regular
  rw [Pi.add_apply,CapWrite.reaction,t,add_zero,Pi.add_apply,map_add] at u
  rw [u,Pi.add_apply,Outside.component_eq (z:=y) h.regular,Outside.component_eq (z:=y) h.regular]
  rfl

end Point

end Ricci5.Survey
