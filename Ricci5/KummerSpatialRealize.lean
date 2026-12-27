import Ricci5.KummerSpatialLich
import Ricci5.KummerALEIdentity

/-! # Realization and regularity of the adapted coordinate tensors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

theorem co_smooth (ha : 0 < a) (hx : x ∈ chart a) (b j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => co a y b j) x := by
  have dr := (disc_pos ha hx.1).ne'
  have nz := (ha.trans hx.1).ne'
  have nd := (sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha.le (by decide : (4:ℕ)≠0))).ne'
  have root : ContDiffAt ℝ ∞ (fun y : Space4 => discRoot a (y 0)) x := by
    unfold discRoot; fun_prop (disch := assumption)
  change ContDiffAt ℝ ∞ (fun y => adaptedForm a y b j) x
  refine Fin.cases ?_ (fun n => ?_) b
  · simp only [adaptedForm_zero,radialLength]
    exact (((contDiffAt_apply ℝ ℝ 0 x).pow 2).div root dr).mul contDiffAt_const
  · simp only [adaptedForm_succ,angularLength]
    have l := (link_smooth n j).contDiffAt (x:=x)
    split_ifs
    · exact (root.div (contDiffAt_const.mul (contDiffAt_apply ℝ ℝ 0 x))
        (mul_ne_zero (by norm_num) nz)).mul l
    · exact ((contDiffAt_apply ℝ ℝ 0 x).div_const 2).mul l

def realize (a : ℝ) (M : Space4 → Mat4) (x : Space4) :=
  form (ALE.inBasis (co a x) (M x))

theorem realize_apply (a : ℝ) (M : Space4 → Mat4) (x v w : Space4) :
    realize a M x v w = form (M x) (θ a x v) (θ a x w) := by
  rw [realize,apply,ALE.inBasis,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rfl

theorem project_realize (ha : 0 < a) (hx : x ∈ chart a) (M : Space4 → Mat4) :
    project a (realize a M) x = M x := by
  funext i j
  rw [project_apply,realize_apply,θ_basis ha hx,θ_basis ha hx,entry]

theorem realize_smooth (ha : 0 < a) (hx : x ∈ chart a)
    {M : Space4 → Mat4} (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x) :
    ContDiffAt ℝ ∞ (realize a M) x := by
  apply smooth (G:=fun z => ALE.inBasis (co a z) (M z))
  intro i j
  simp only [ALE.inBasis,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum fun s _ => (ContDiffAt.sum fun u _ =>
    (co_smooth ha hx u i).mul (h _ _)).mul (co_smooth ha hx s j)

end Ricci5.Spatial
