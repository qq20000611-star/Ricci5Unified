import Ricci5.KummerOffsetZero

/-! # Evaluation of the source on the zero correction -/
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

open Kummer.Residual (jet_ext spatial)

theorem basis (A : Site) (z : Y) : Canvas.sample (A.take 0) z = 0 := by
  have e : Canvas.sectionAt (A.take 0) z.1 (BaseMetric.height z.2) =
      fun _ => (0 : Form Canvas.Room) := by
    funext p
    have l : live (A.take 0) (z.1, Canvas.point (BaseMetric.height z.2) p) = 0 := by
      funext j
      simp [live,Site.take]
    rw [Canvas.sectionAt,l]
    apply ContinuousLinearMap.ext; intro y; apply ContinuousLinearMap.ext; intro w
    rw [Canvas.decode_apply]
    simp [ProductAtlas.value,show ProductAtlas.sq 0 = 0 from rfl,Spatial.form,Kummer.Residual.bundle_apply]
  rw [Canvas.sample,e]
  simp [spatial]

omit [FlatShape] in
theorem baseline {H : Pencil.Sheet C2} {v : Stroke} (h : H.Sound v.value q)
    (y w : Canvas.Room) :
    (H.input v q).source Canvas.frame 0 y w = -(H.input v q).free Canvas.frame y w := by
  simpa using (H.input v q).normalized Canvas.frame 0 y w 0 (by
    rw [zero_smul]; exact Ribbon.good h)

theorem blank {v : Stroke} (h : Mark.Band v.value) (A : Site) (z : Y) (y w : Canvas.Room) :
    Canvas.decode (Canvas.output (Canvas.plate patch A.index) v (A.take 0) z) y w =
      -((Canvas.plate patch A.index).input v (BaseMetric.lateral z.2)).free Canvas.frame y w := by
  have d := Canvas.plate_sound h fits.pos A.index (BaseMetric.lateral z.2)
  rw [Canvas.output,basis,Canvas.decode_encode (Pencil.Input.sym (Ribbon.good d) Canvas.frame)]
  exact baseline d y w

end Ricci5.Offset
