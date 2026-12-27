import Ricci5.KummerFluidMatch
import Ricci5.KummerCoveringCriterion
import Ricci5.KummerChannelLow

/-! # Identification of squared Ricci curvature on every heat patch -/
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

theorem curved : Covering.Identified s₀ := by
  intro A w k e v
  let z := (Weld.place s₀ A).map w
  have m : z ∈ region L A := (Weld.place s₀ A).map.map_source k
  have j : Motion.pack (Motion.unpack z) ∈ e.S := by rw [Motion.pack_back]; exact v
  have d := e.low (p:=Motion.unpack z) j
  have a := match_energy s₀ m d
  have r : Motion.sl (Channel.coordinates e.φ) (Motion.unpack z).1 (eu.symm z.2) =
      (Weld.place s₀ A).code e w := by
    change (fun i => e.φ i (Motion.pack (Motion.unpack z))) = _
    rw [Motion.pack_back]
    rfl
  rw [r] at a
  exact a.symm

end Ricci5.Fluid
