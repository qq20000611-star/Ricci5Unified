import Ricci5.CapReflectedRigidity
import Ricci5.EguchiHansonPowerHeat

/-! Reflected energy rigidity, applied in the concrete volume measure. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}


theorem PowerHeat.rigid (u : PowerHeat ha c T) (hc : 0<c) (ht : t≤T) (z y : ℝ) :
    u.W.val t z=u.W.val T y := by
  apply Measure.eq_of_ae_eq (μ:=chartVol ha) _ (u.W.continuous t ht z)
    (u.W.continuous T le_rfl y)
  have e := u.heat.reflected_rigidity hc (fun _ h => u.bound h) ht z y
  rw [u.value_eq ht,u.value_eq le_rfl] at e
  have r := u.W.rep ha ht z
  rw [e] at r
  exact r.trans (u.W.rep ha le_rfl y).symm

end Ricci5.EguchiHanson.Link
