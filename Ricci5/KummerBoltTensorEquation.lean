import Ricci5.KummerBoltTensorLeaf

/-! # The transverse equation and compatibility of its forcing -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTensor

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value assign)
open AxisHeat (E Field Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem four (a : t < T) (u : ℝ) (d : Bool) (m x y : Space4) :
    lich (standard 4) (spatial (BoltFrame.metric V) m) (BoltFrame.sharp V m)
      (spatial (BoltFrame.expr (H (sectionAt live U t u) d)) m) x y =
      BoltFrame.expr (H (sectionAt velocity U t u) d) m x y -
      BoltFrame.expr (H (sectionAt accel U t u) d) m x y := by
  have h := k.product a d u m (standard 4) (up x) (up y)
  rw [lap_HH _ _ _ _ _ (BoltScalar.flat k.band k.area _ m),inv_one,one_mul,
    twice k a,leaf k a] at h
  exact eq_sub_of_add_eq' h.symm

theorem temporal (a : t < T) (u : ℝ) :
    BoltFrame.Match (H (sectionAt velocity U t u)) :=
  match_of fun _ h => k.change_time a u false h

theorem axial (a : t < T) (u : ℝ) :
    BoltFrame.Match (H (sectionAt accel U t u)) :=
  match_of fun _ h => k.change_zz a u false h

end Ricci5.BoltTensor
