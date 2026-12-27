import Ricci5.KummerBoltProfileLocal

/-! # The columns use unit tangent vectors for the product metric -/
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

omit k in
theorem physical_unit (m : V ∈ Mark.directions) (w : OpenChart) (i : Fin 4) :
    BoltRate.mass V (pos w) (CapRead.embed (e w i)) = 1 := by
  have a := BoltColumns.mem w
  have h := BoltFrame.isometry one_pos a (Mark.allowed m) (show PeriodFrame.magnitude V = 1^2 by rw [one_pow]; exact m.1) false
    (Spatial.basis 1 i (BoltColumns.point w)) (Spatial.basis 1 i (BoltColumns.point w))
  rw [Spatial.length one_pos a,BoltFrame.metric,BoltFrame.eval one_pos a,Spatial.θ_basis one_pos a] at h
  rw [BoltRate.mass,BaseMetric.value_stack (Mark.affine_symm _ _),CapRead.embed_eq]
  simp only [BaseMetric.height,BaseMetric.lateral,ProductAtlas.flat.symm_apply_apply,zero_mul,zero_add]
  exact h.symm.trans (by simp [Spatial.unit])

theorem unit (w : OpenChart) (i : Fin 4) :
    BoltRate.mass V (pos w) (CapRead.embed (e w i)) = 1 := physical_unit k.direction w i

theorem test {C : ℝ} (a : 0 ≤ C) (w : OpenChart)
    (h : BoltRate.Test V (pos w) (S false (pos w)) C) :
    ‖field S w‖ ≤ 4*C := by
  refine BoltColumns.norm_le (BoltColumns.point w 3) (A:=mat w (S false (pos w))) a ?_
  intro i j
  exact h (unit k w i).le (unit k w j).le

end Ricci5.BoltProfile
