import Ricci5.KummerBoltMomentPair

/-! # All three physical kernel moments, including the orientation sign -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltMoment

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltColumns (point atBox)
open BoltProfile (raw pos e)
open Kummer.Residual
open MeasureTheory
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {a r u t g S T : ℝ} {w : OpenChart} {y : EulerShell} {x v : Space4}
    {i j : Fin 4} {m : Fin 3} {p : C2} {b : Tip} {d : Bool} {ξ : ALE.Spin}
    {H : Bool → C2 → Form C2} {Q : Space4 → Mat4}

theorem sign (m : Fin 3) :
    signedAxis m = ALE.testAxis m ∨ signedAxis m = -ALE.testAxis m := by
  fin_cases m
  · right
    funext i
    fin_cases i <;> simp [signedAxis,ALE.testAxis]
  · left
    funext i
    fin_cases i <;> simp [signedAxis,ALE.testAxis]
  left
  funext i
  fin_cases i <;> simp [signedAxis,ALE.testAxis]

theorem neg (a : ℝ) (u : ℝ → ℝ) (ξ : ALE.Spin) (F : FrameJet.Field) :
    CapTest.mass a u (-ξ) F = -CapTest.mass a u ξ F := by
  rw [CapTest.mass,CapTest.mass,←integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  simp only [CapTest.tested,tensorMode,modeMatrix,right_neg,neg_mul,smul_neg,contract,colDot,
    Matrix.neg_apply,Finset.sum_neg_distrib,mul_neg]

theorem mass_zero (h : 0 < a) (l : ALE.regular ξ) (b : a^2 = PeriodFrame.magnitude ξ)
    (e : Recenter.pick ξ Q = 0) (m : Fin 3) :
    CapTest.mass a (mask a) (signedAxis m) (CapTest.frame a Q) = 0 := by
  have c : Recenter.measure (a^2) Q = 0 := b.symm ▸ Recenter.zero_of_rotate l e
  have u : CapTest.mass a (mask a) (ALE.testAxis m) (CapTest.frame a Q) = 0 := by
    rw [←CapTest.moment h,mask,VolumeRead.ordinary h]
    exact congrFun c m
  rcases sign m with q|q
  · rw [q,u]
  rw [q,neg,u,neg_zero]

end Ricci5.BoltMoment
