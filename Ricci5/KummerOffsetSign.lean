import Ricci5.KummerOffsetSupport

/-! # Exact sign and normalization of the physical cap projection -/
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

theorem signed (b : Tip) (r : ℝ) :
    TestZone.read patch (raw L a.l a.H) (source L a.l a.H 0) b t (Circle.exp r) =
      -((line L a.l a.H t r).speed - (line L a.l a.H t r).bend) := by
  let F := source L a.l a.H 0
  let B := TestZone.restrict patch b F t r
  let H := Meridian.physical (Spatial.standard 4) (line L a.l a.H t r)
  let V := (line L a.l a.H t r).value
  have d : VolumeRead.Admissible (PeriodFrame.magnitude V) B := by
    dsimp only [V]
    rw [value m]
    exact allowed m (Rhythm.local_source v e a rfl a.phase (zero _ _ _ k)) b r
  have j := d.sub d
  rw [sub_self] at j
  have i : EqOn (0 - B) H (TestZone.sees (PeriodFrame.magnitude V)) := by
    intro y l
    change 0 - TestZone.restrict patch b F t r y = _
    rw [zero_sub,support m v e k b r l,Pi.neg_apply,neg_neg]
  have w := TestZone.pick_eq (v:=V) (band m r).pos i
  rw [Recenter.pick_minus _ j d,TestZone.pick_zero,zero_sub] at w
  rw [TestZone.at_exp fits,MomentFlow.path m,←value m,←Meridian.pick (Spatial.standard 4)
    (band m r) (small m r)]
  exact neg_eq_iff_eq_neg.mp w

theorem diffusion (b : Tip) (r : ℝ) :
    TestZone.read patch (raw L a.l a.H) (source L a.l a.H 0) b t (Circle.exp r) =
      -Assembly.diffusion L.slab 0 (L.b+t,r) (L.field a.l a.H) := by
  rw [signed m v e k]
  congr 1
  funext i
  simp [Assembly.diffusion,Terminal.heat,show L.slab.a = 1 from L.pars.speed,
    Rhythm.line,Rhythm.make,Stroke.speed,Stroke.bend,axis]

end Ricci5.Offset
