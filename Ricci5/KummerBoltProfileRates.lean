import Ricci5.KummerBoltProfileLocal

/-! # Rates along the time and axial lines of the same tensor -/
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltProfile

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J live value assign)
open AxisHeat (E Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → AxisHeat.Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}
open EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltTensor (Data sectionAt H matrix)
open scoped Matrix.Norms.Elementwise
variable {S : Data} {i j : Fin 4} {w : OpenChart}
    {D : (J → AxisHeat.Field) → Y → ProductAtlas.Fibre}

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem dt (a : t < T) (u : ℝ) (w : OpenChart) :
    HasDerivAt (fun r => field (sectionAt live U r u) w)
      (field (sectionAt velocity U t u) w) t :=
  (map w).hasFDerivAt.comp_hasDerivAt t (k.dt a u false (pos w))

theorem dz (a : t < T) (u : ℝ) (w : OpenChart) :
    HasDerivAt (fun r => field (sectionAt live U t r) w)
      (field (sectionAt first U t u) w) u :=
  (map w).hasFDerivAt.comp_hasDerivAt u (k.dz a u false (pos w))

theorem dzz (a : t < T) (u : ℝ) (w : OpenChart) :
    HasDerivAt (fun r => field (sectionAt first U t r) w)
      (field (sectionAt accel U t u) w) u :=
  (map w).hasFDerivAt.comp_hasDerivAt u (k.dzz a u false (pos w))

theorem shift (a : t < T) (b : r ≤ 0) (u : ℝ) (w : OpenChart) :
    HasDerivAt (fun s => field (sectionAt live U (s+t) u) w)
      (field (sectionAt velocity U (r+t) u) w) r := by
  have l := (dt k (by linarith : r+t < T) u w).scomp r ((hasDerivAt_id' r).add_const t)
  simpa only [Function.comp_def,one_smul] using l

end Ricci5.BoltProfile
