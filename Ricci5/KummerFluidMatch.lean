import Ricci5.KummerFluidPull

/-! # Every intrinsic heat isometry reads the same energy of the perturbed solution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback Change)
open BaseMetric (placed tangent height lateral)
open HeatGauge (eu)
open Canvas (Room frame decode sample point sectionAt plate)
open AxialFamily (patch fits)
open Nonlinear (Solution)
open Epoch (stop region line perturb law)
open Osculate (Curve)
variable [FlatShape] {L : Kummer.Main.Setup} {l : ℝ} {A : Site}
  {z : Y} {t : ℝ} {X : FiveManifold} {p : Room}

variable (s₀ : Solution L l)

theorem match_energy (m : z ∈ region L A) {h : LocalMetric.MetricField} {φ : Space5 → Space5}
    (c : Intrinsic.Low (HeatGauge.field (law s₀ A).m z.1) h φ (eu.symm z.2)) :
    energy (Weld.state s₀ A z) = ScalarFlow.energy h (φ (eu.symm z.2)) := by
  let o : Room := (0,lateral z.2)
  let F := lift (height z.2) φ
  have a := Canvas.realized z.2
  have e : tangent (F o) = φ (eu.symm z.2) := by
    dsimp only [F,o,lift]
    rw [tangent.apply_symm_apply,a]
  have d : LocalMetric.RegularAt h (tangent (F o)) := by
    rw [e]
    exact c.target
  rw [←e,←energy_target d]
  rw [←a] at c
  have k := lift_smooth c.smooth
  exact transfer s₀ m k (field_smooth d) (k.continuousAt.eventually (field_symm d))
    (metric d) (pull_source c (source_at s₀ m))

end Ricci5.Fluid
