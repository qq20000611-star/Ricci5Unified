import Ricci5.KummerBoltProfileSplit

/-! # Complete rigidity of an ancient bolt model with three vanishing moments -/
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

theorem all (a : t < T) (b : field (sectionAt live U t u) = 0)
    (d : Bool) (p : C2) : live (U d) (place t u p) = 0 := by
  have h (q : C2) : live (U false) (place t u q) = 0 := by
    refine recover ?_ (north k a b q)
    rw [←BoltTrace.at_chart,BoltTrace.row_zero k a]
  cases d with
  | false => exact h p
  | true =>
    let F := fun q => live (U true) (place t u q)
    have c : Continuous F := by
      refine continuous_pi fun j => continuous_iff_continuousAt.mpr fun q => ?_
      exact (k.regular (z:=place t u q) a true j).value.comp (f:=place t u)
        (show Continuous (place t u) by unfold place; fun_prop).continuousAt
    refine closure_minimal (s:=BoltScalar.free) (t:=F ⁻¹' {0}) ?_
      (isClosed_singleton.preimage c) (BoltScalar.dense p)
    intro q m
    change live (U true) (place t u q) = 0
    rw [k.compatible a u true q m.1,Bool.not_true,h,map_zero]

theorem vanish (a : t < T) {z : ℝ}
    {I : Type*} {l : Ultrafilter I} (m : Kato.Moment l (field (sectionAt live U t z)))
    (u : ℝ) (d : Bool) (p : C2) : live (U d) (place t u p) = 0 :=
  all k a (rigidity k a m u) d p

end Ricci5.BoltProfile
