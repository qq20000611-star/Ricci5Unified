import Ricci5.KummerMountJets
import Ricci5.KummerSpatialNatural

/-! # A classical pointwise formula for the nonlinear operator in the raw coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Mount

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}

theorem classical {G : Input X} (e : G.Valid h) (a : Frame (Space X) ι)
    (p : X) (k : G.twist = G.shift.twist p G.motion G.slope) (y z : Space X) :
    G.flow a h y z =
      G.shift.rate (G.base+h) G.dt p (G.shift.J y) (G.shift.J z) -
      lie (G.shift.coord (G.base+h)) (up G.motion) (up.comp G.slope) (G.shift.J y)
        (G.shift.J z) +
      modified a (G.shift.coord G.base) (G.shift.sharp G.ref)
        (G.shift.coord (G.base+h)) (G.shift.sharp (G.inv h)) (G.shift.J y) (G.shift.J z) := by
  rw [G.shift.rate_lie,G.shift.modified_eq e.shear a e.metric e.total,←k]
  rfl

theorem equation (e : (H.input u x).Valid h) (a : Frame (Space X) ι) (y z : Space X) :
    (H.input u x).flow a h y z =
      (H.shear u x).rate (H.back u x+h) (H.dt u x) (H.mixed u x)
        ((H.shear u x).J y) ((H.shear u x).J z) -
      lie ((H.shear u x).coord (H.back u x+h)) (up (H.advect u x)) (up.comp (H.slope u x))
        ((H.shear u x).J y) ((H.shear u x).J z) +
      modified a ((H.shear u x).coord (H.back u x))
        ((H.shear u x).sharp (H.input u x).ref)
        ((H.shear u x).coord (H.back u x+h)) ((H.shear u x).sharp ((H.input u x).inv h))
        ((H.shear u x).J y) ((H.shear u x).J z) :=
  classical e a (H.mixed u x) rfl y z

end Ricci5.Mount
