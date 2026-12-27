import Ricci5.KummerFluidInvariant
import Ricci5.KummerOsculateTransfer
import Ricci5.KummerWeldAtlas

/-! # Spatial osculation of the nonlinear period solution -/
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

def path (z : Y) (r : ℝ) :=
  Rhythm.line L l s₀.X (z.1+stop L) (r+height z.2)

@[simp] theorem path_zero (z : Y) : path s₀ z 0 = line s₀ z := by
  rw [path,zero_add]
  rfl

theorem curve (m : z ∈ region L A) : Curve (path s₀ z) := by
  have d : L.b+(z.1+stop L) ∈ L.slab.I := Rhythm.inside (Epoch.active m) 0
  have a i := (Kummer.Main.Setup.field_regular s₀.mem i).1
  constructor
  · intro u
    apply hasDerivAt_pi.mpr
    intro i
    exact ((a i).space _ d (u+height z.2)).comp_add_const u (height z.2)
  · intro u
    apply hasDerivAt_pi.mpr
    intro i
    exact ((a i).second _ d (u+height z.2)).comp_add_const u (height z.2)
  apply continuous_pi
  intro i
  have c := (Kummer.Main.Setup.field_regular s₀.mem i).2 .zz
  exact c.comp_continuous (continuous_const.prodMk (continuous_id.add continuous_const))
    (fun _ => d)

end Ricci5.Fluid
