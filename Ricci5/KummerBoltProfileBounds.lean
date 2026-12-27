import Ricci5.KummerBoltProfileFlow
import Ricci5.KummerBoltProfileEnvelope
import Ricci5.KummerBoltProfileLength

/-! # Power decay of the differentiated terms, boundedness of the original solution -/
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

theorem bounded (a : t < T) : (flow k a).Bounded := by
  intro w
  have n : 0 ≤ 1600*M / BoltRate.span (pos w) := div_nonneg
    (mul_nonneg (by norm_num) k.pos.le) (BoltRate.pos _).le
  refine ⟨4 * (1600*M / BoltRate.span (pos w)),fun r b z => ?_⟩
  exact test k (S:=sectionAt live U (r+t) z) n w
    (BoltRate.all k ((add_le_of_nonpos_left b).trans_lt a) z false (pos w)).base

theorem estimates (a : t < T) : (flow k a).Estimates 1 (51200*M) := by
  have n (w : OpenChart) : 0 ≤ 1600*M / BoltRate.span (pos w)^3 :=
    div_nonneg (mul_nonneg (by norm_num) k.pos.le) (pow_nonneg (BoltRate.pos _).le _)
  refine ⟨one_pos,mul_nonneg (by norm_num) k.pos.le,?_,?_⟩
  · intro r b z w
    exact (test k (S:=sectionAt velocity U (r+t) z) (n w) w
      (BoltRate.all k ((add_le_of_nonpos_left b).trans_lt a) z false (pos w)).time).trans
        (cubic k.pos.le w)
  intro r b z w
  exact (test k (S:=sectionAt accel U (r+t) z) (n w) w
    (BoltRate.all k ((add_le_of_nonpos_left b).trans_lt a) z false (pos w)).axial).trans
      (cubic k.pos.le w)

theorem rigidity (a : t < T) {z : ℝ}
    {I : Type*} {l : Ultrafilter I} (m : Kato.Moment l (field (sectionAt live U t z))) (u : ℝ) :
    field (sectionAt live U t u) = 0 := by
  rw [←terminal k a] at m ⊢
  exact m.vanish one_pos (estimates k a) (bounded k a) 0 le_rfl u

end Ricci5.BoltProfile
