import Ricci5.KummerSafetyVanish

/-! # Recovering the exact central metric from each normalized geometric state -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

open Reading (center)
open Microscope (atTime angle)

def farBase (q : Probe a) := far q (Frozen.model fits q.focus.spin)
def capBase (q : Core a) := cap q (Frozen.model fits q.spin)

theorem far_metric (q : Probe a) :
    (q.state (center a.T q.radius q.t,0)).1.val = build (farBase q) := by
  let z : Y := (center a.T q.radius q.t,0)
  have d : (Lens.zoom q.shift q.radius q.x).act z = (q.t,q.x) :=
    q.valid.admits.reconstruct q.x
  have f : atTime q.shift q.radius z = q.t := congrArg Prod.fst d
  have b : q.current z = q.focus.spin := by
    change a.path (atTime q.shift q.radius z) (Circle.exp (Microscope.angle q.focus.u q.radius z)) = _
    rw [f]
    simp [Microscope.angle,z,Microscope.Focus.spin,Reading.Probe.focus]
  change (layer (Lens.inspectAll 1 q.shift q.radius q.x
    (component (Frozen.model fits (q.current z)))) z).val = _
  rw [layer_base,Lens.live_all,b,d,one_smul]
  rfl

theorem cap_metric (q : Core a) :
    (q.coeffs (center a.T q.radius q.t,0)).1.val = build (capBase q) := by
  let z : Y := (center a.T q.radius q.t,0)
  have d : (Lens.zoom q.shift q.radius q.origin).act z = (q.t,q.origin) :=
    q.admits.reconstruct q.origin
  have f : (q.locate.act z).1 = q.t := congrArg Prod.fst d
  have b : q.current z = q.spin := by
    rw [CapLens.Core.current,f,q.axis]
    simp [Microscope.angle,z,CapLens.Core.spin]
  change (layer (Lens.inspectAll 1 q.shift q.radius q.origin
    (CapLens.carry q.mass q.b q.d (Frozen.model fits (q.current z)))) z).val = _
  rw [layer_base,Lens.live_all,b,d,one_smul]
  rfl

end Ricci5.Safety
