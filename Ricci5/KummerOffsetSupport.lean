import Ricci5.KummerOffsetStage
import Ricci5.KummerEndLocalCore

/-! # Pointwise evaluation of the zero-correction residual on the cap test -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Offset

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
variable [FlatShape] {U V : Tensor} {B : ℝ} {P : FiveManifold} {A : Site}
    {a : Stage L} {j : Cascade.Universe L c l M} {b : Tip} {o : ℝ} {q : C2}
open Cascade (Universe phase state ball)
open Kummer.Residual (Form Space Jet up)
open EguchiHanson (Space4 Mat4)
open Rhythm (line source residual Safe)

variable (m : t ∈ Icc 0 a.T)
include m

variable (v : Pond.Prepared L a.l) (e : Safe L c a.l M) (k : 0 ≤ M)
include v e k

theorem support (b : Tip) (r : ℝ) :
    EqOn (TestZone.restrict patch b (source L a.l a.H 0) t r)
      (-(Meridian.physical (Spatial.standard 4) (line L a.l a.H t r)))
      (TestZone.sees (PeriodFrame.magnitude (line L a.l a.H t r).value)) := by
  intro y l
  have h := band m r
  have j := EndLocal.core h (aperture m r) l
  let d := (arc_at r).choose
  have p : r ∈ d.map.target := (arc_at r).choose_spec
  let A := CapRead.site b false d
  let z : Y := (t,EndLocal.coords y r)
  have g : z.2 ∈ BaseMetric.domain patch A := EndLocal.domain j p fits b
  have f := Rhythm.formula v e a.phase (zero _ _ _ k) (Pond.inside m) g
  have o : BaseMetric.height z.2 = r := by simp [z,EndLocal.coords,BaseMetric.height]
  have a₀ : BaseMetric.lateral z.2 = BoltFrame.point false y := by simp [z,EndLocal.coords,BaseMetric.lateral]
  rw [o] at f
  funext i n
  let D := fderiv ℝ (BoltFrame.point false) y
  let u := Spatial.unit i
  let w := Spatial.unit n
  change CapRead.field patch b (source L a.l a.H 0) t r false (BoltFrame.point false y)
    (D u) (D w) = -((Meridian.radial.input (line L a.l a.H t r) y).free (Spatial.standard 4).axial (up u) (up w))
  rw [CapRead.at_site (j.locality fits) p,CapRead.full fits
    (by rw [EndLocal.radius j.regular]; exact j.small.le),one_smul,CapRead.block_eq]
  change Canvas.decode (live (A.take (source L a.l a.H 0)) z) (up (D u)) (up (D w)) = _
  rw [f,blank h,a₀,Meridian.read h fits j b]
  rfl

end Ricci5.Offset
