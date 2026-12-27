import Ricci5.KummerSurveyReaction

/-! # Pulling the normalized tensor equation through the limit -/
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

variable (d₀ : Scene L c n)
  (m : Timed p 1 (time w.toArchive) (fun i => origin (σ i) (δ i) z) δ (Puncture.mark z))
include d₀ m

theorem residual (j : J) :
    Tendsto (fun i => Horizon.eval (symbol w σ δ X z i) (fun k => value w σ δ g X k i) j z)
      p (𝓝 0) := by
  have k := (a₀.datum m j).add (a₀.pulse_small d₀ j)
  rw [zero_add] at k
  apply k.congr'
  filter_upwards [a₀.equation j] with i u
  rw [u,mul_add]

theorem defect (f : Tendsto (symbol w σ δ X z) p (𝓝 Horizon.frozen)) (j : J) :
    Tendsto (fun i => Puncture.deficit (value w σ δ g X j i) z) p (𝓝 0) := by
  have v := Horizon.difference (W:=fun i j => value w σ δ g X j i) (z:=z) f
    (fun k => Puncture.Bound.converges L.p.holder (a₀.control m k)) j
  simpa only [sub_add_cancel,zero_add] using v.add (a₀.residual d₀ m j)

theorem limit {H : Horizon.State} (f : Tendsto (symbol w σ δ X z) p (𝓝 H)) (j : J) :
    Horizon.eval H (fun j => Cylinder.limit p (value w σ δ g X j)) j z = 0 :=
  tendsto_nhds_unique (Horizon.current (W:=fun i j => value w σ δ g X j i) (z:=z) f
    (fun k => Puncture.Bound.converges L.p.holder (a₀.control m k)) j) (a₀.residual d₀ m j)

end Point

end Ricci5.Survey
