import Ricci5.KummerCapWriteMatch

/-! # Calculating the written tensor in the fixed radial coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open EguchiHanson EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open ALE (fromEuler eulerJac)
open BoltFrame (material point)
variable {x : Space4} (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem pull (u : Spin) (y : Space4) :
    Spatial.form (material (emission a u) (fromEuler a x)) (fderiv ℝ (fromEuler a) x y)
      (fderiv ℝ (fromEuler a) x y) =
      Spatial.form (ALE.trimmed a u (fromEuler a x))
        (fderiv ℝ (fromEuler a) x y) (fderiv ℝ (fromEuler a) x y) := by
  rw [BoltFrame.material_at,BoltFrame.compose ha hx,BoltFrame.tangent ha hx,
    BoltFrame.point_north,diag,Spatial.jac_eq ha hx]
  exact (ALE.pull_trim ha hx u y).symm

omit [FlatShape] in
theorem pull_symm (u : Spin) (y z : Space4) :
    Spatial.form (ALE.trimmed a u (fromEuler a x))
        (fderiv ℝ (fromEuler a) x y) (fderiv ℝ (fromEuler a) x z) =
    Spatial.form (ALE.trimmed a u (fromEuler a x))
        (fderiv ℝ (fromEuler a) x z) (fderiv ℝ (fromEuler a) x y) := by
  simp only [ALE.trimmed,Spatial.apply,Matrix.smul_mulVec,dotProduct_smul]
  simp only [← Spatial.apply,← Spatial.pull_matrix ha hx,ALE.TT_pull ha hx]
  rw [show Spatial.form _ y z = Spatial.mode a u x y z from rfl,
    Spatial.mode_symm a u x y z]
  rfl

end Ricci5.CapWrite
