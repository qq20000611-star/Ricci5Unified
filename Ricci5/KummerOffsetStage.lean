import Ricci5.KummerOffsetBase

/-! # The actual stroke and the localized cap projection at an arbitrary time -/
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

theorem value (r : ℝ) :
    (line L a.l a.H t r).value = a.path t (Circle.exp r) := by
  rw [←Rhythm.read a.phase (Pond.inside m),Rhythm.value,MomentFlow.path m]

theorem aperture (r : ℝ) : 256 * Mark.scale (line L a.l a.H t r).value < patch := by
  rw [value m]; exact a.aperture _ _

theorem band (r : ℝ) : Mark.Band (line L a.l a.H t r).value := by
  rw [value m]; exact a.valid.ready.band _ _

theorem small (r : ℝ) : Recenter.Small (line L a.l a.H t r).value := by
  rw [value m]; exact ⟨(a.valid.ready.band _ _).1,a.valid.ready.small _ _⟩

theorem allowed (f : Forcing a.T L.p.α U) (b : Tip) (r : ℝ) :
    VolumeRead.Admissible (PeriodFrame.magnitude (a.path t (Circle.exp r)))
      (TestZone.restrict patch b U t r) :=
  (show CapRead.Source a.T patch L.p.α a.path U from
    ⟨a.valid.ready.toThin,fits,a.cut.pos,L.p.holder,f⟩).admits b m r

theorem subtract (f : Forcing a.T L.p.α U) (g : Forcing a.T L.p.α V) (b : Tip) (r : ℝ) :
    TestZone.read patch (raw L a.l a.H) (U-V) b t (Circle.exp r) =
      TestZone.read patch (raw L a.l a.H) U b t (Circle.exp r) -
        TestZone.read patch (raw L a.l a.H) V b t (Circle.exp r) := by
  simp only [TestZone.at_exp fits,MomentFlow.path m]
  rw [CapRead.sub_field,Transverse.material_sub]
  exact Recenter.pick_minus _ (allowed m f b r) (allowed m g b r)

end Ricci5.Offset
