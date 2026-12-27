import Ricci5.KummerBoltProfileBounds

/-! # Vanishing of the actual transverse block on the Euler box -/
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

theorem projected (a : BoltFrame.Match (H S)) (b : field S = 0)
    {y : EulerShell} (l : y ∈ regularBox 1) : matrix S (coords y) = 0 := by
  rw [field_eq a] at b
  rw [←BoltColumns.recover (matrix S) l,b,sliceMatrix,Pi.zero_apply]
  simpa only [zero_smul] using adapted_smul (coords y 3) 0 0

omit [FlatShape] in
theorem detects (l : x ∈ chart 1) (a : matrix S x = 0) (v w : Space4) :
    BoltTensor.pull S x v w = 0 := by
  have f (i j : Fin 4) :
      BoltTensor.pull S x (Spatial.basis 1 i x) (Spatial.basis 1 j x) = 0 :=
    congrArg (fun M : Mat4 => M i j) a
  rw [←Spatial.expansion one_pos l v,←Spatial.expansion one_pos l w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,f,smul_zero,Finset.sum_const_zero]

variable (k : Model V T M U)
include k

theorem on_box (a : t < T) (b : field (sectionAt live U t u) = 0)
    {y : EulerShell} (l : y ∈ regularBox 1) :
    H (sectionAt live U t u) false (EHBolt.eulerPoint 1 (coords y)) = 0 := by
  let S := sectionAt live U t u
  have g := (BoltTensor.classical k a u).overlap
  have m := coords_chart l
  let c := BoltFrame.relabel one_pos m k.area false
  have h (i j : Space4) : BoltFrame.expr (H S false) (BoltFrame.spherical false 1 (coords y)) i j = 0 := by
    obtain ⟨v,rfl⟩ := c.J.surjective i
    obtain ⟨w,rfl⟩ := c.J.surjective j
    exact (BoltFrame.pulled one_pos m g false v w).symm.trans (detects m (projected g b l) v w)
  apply ContinuousLinearMap.ext
  intro i
  apply ContinuousLinearMap.ext
  intro j
  simpa only [BoltFrame.expr_apply,BoltFrame.spherical,BoltFrame.mapped,Function.comp_apply,
    encode.symm_apply_apply,BoltFrame.point_north,zero_apply] using h (encode i) (encode j)

end Ricci5.BoltProfile
