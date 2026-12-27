import Ricci5.KummerBoltTraceObservables

/-! # Continuity of the intrinsic scalar tests on each ancient time slab -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTrace

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model tensor axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value)
open AxisHeat (E Field Y)
open BoltRate (span mass)
open CovariantScalar (lap)
variable {V : ALE.Spin} {U : Bool → J → Field} {A : J → Field}
    {p q₀ : C2} {d : Bool} {f : Quantity} {w x y : Tangent} {t u T M r : ℝ}

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem field_cont (j : r < T) (d : Bool) :
    ContinuousOn (fun q : HeatPoint => tensor (U d) q.1 (chart q.2.1 q.2.2)) (pastSet r) := by
  intro q l
  have m := lt_of_le_of_lt (show q.1 ≤ r from l.1) j
  have e : ContinuousAt (fun y : HeatPoint => place y.1 y.2.1 y.2.2) q := by
    unfold place
    fun_prop
  have c : ContinuousAt (fun y : HeatPoint => live (U d) (place y.1 y.2.1 y.2.2)) q :=
    continuousAt_pi.mpr fun i => (k.regular (z:=place q.1 q.2.1 q.2.2) m d i).value.comp (f:=fun y : HeatPoint => place y.1 y.2.1 y.2.2) e
  simp only [at_chart]
  exact (form.continuous.continuousAt.comp c).continuousWithinAt

theorem tr_cont (j : r < T) (d : Bool) :
    ContinuousOn (fun q : HeatPoint => tr V U q.1 q.2.1 d q.2.2) (pastSet r) := by
  have m := field_cont k j d
  have b : ContinuousOn (fun q : HeatPoint => B V (chart q.2.1 q.2.2)) (pastSet r) :=
    ((dual k).continuous.comp (show Continuous (fun q : HeatPoint => chart q.2.1 q.2.2)
      by unfold chart; fun_prop)).continuousOn
  simp only [tr,CovariantScalar.trace,Frame.trace]
  exact continuousOn_finsetSum _ fun i _ =>
    (m.clm_apply continuousOn_const).clm_apply (b.clm_apply continuousOn_const)

theorem sq_cont (j : r < T) (d : Bool) :
    ContinuousOn (fun q : HeatPoint => sq V U q.1 q.2.1 d q.2.2) (pastSet r) := by
  have m := (field_cont k j d).clm_apply (continuousOn_const (c:=(axis:Tangent)))
  have b : ContinuousOn (fun q : HeatPoint => B V (chart q.2.1 q.2.2)) (pastSet r) :=
    ((dual k).continuous.comp (show Continuous (fun q : HeatPoint => chart q.2.1 q.2.2)
      by unfold chart; fun_prop)).continuousOn
  exact m.clm_apply (b.clm_apply m)

end Ricci5.BoltTrace
