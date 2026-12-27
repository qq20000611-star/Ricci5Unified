import Ricci5.KummerBoltProfileLocal

/-! # Continuity of the four column fields on the open chart -/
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

theorem continuous (h : Continuous (S false)) : Continuous (field S) := by
  have a : Continuous (fun w => mat w (S false (pos w))) := by
    refine continuous_matrix fun i j => ?_
    exact ((CapRead.block.continuous.comp (h.comp pos_cont)).clm_apply (e_cont i)).clm_apply
      (e_cont j)
  have l : Continuous (fun w => BoltColumns.point w 3) := (continuous_apply 3).comp BoltColumns.cont
  have b := BoltColumns.pack_cont.comp (l.prodMk a)
  unfold field map
  simp only [ContinuousLinearMap.comp_apply]
  exact b

theorem joint (t u : ℝ)
    (a : ∀ q j, ContinuousAt (fun z => D (U false) z j) (place t u q)) :
    Continuous (field (sectionAt D U t u)) := by
  apply continuous
  refine continuous_pi fun j => continuous_iff_continuousAt.mpr fun q => ?_
  exact (a q j).comp (f:=place t u) (show Continuous (place t u) by unfold place; fun_prop).continuousAt

variable (k : Model V T M U)
include k

theorem con (a : t < T) (u : ℝ) : Continuous (field (sectionAt live U t u)) :=
  joint t u fun q j => (k.regular (z:=place t u q) a false j).value

theorem ct (a : t < T) (u : ℝ) : Continuous (field (sectionAt velocity U t u)) :=
  joint t u fun q j => (k.regular (z:=place t u q) a false j).rate

theorem cz (a : t < T) (u : ℝ) : Continuous (field (sectionAt first U t u)) :=
  joint t u fun q j => (k.regular (z:=place t u q) a false j).first 0

theorem czz (a : t < T) (u : ℝ) : Continuous (field (sectionAt accel U t u)) :=
  joint t u fun q j => (k.regular (z:=place t u q) a false j).second 0 0

end Ricci5.BoltProfile
