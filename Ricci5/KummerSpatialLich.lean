import Ricci5.KummerSpatialAction

/-! # Identification of the transverse linearized operator with the exact Euler model -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem project_lich {I : Type*} [Fintype I] (f : Frame Space4 I)
    (d : ContDiffAt ℝ 2 H x) (s : Mark.Symm (H x)) (i j : Fin 4) :
    lich f (spatial (G a) x) (B a x) (spatial H x) (basis a i x) (basis a j x) =
      tensorLichnerowicz a (project a H) x i j := by
  have u : ∀ y z, ricci (orth ha hx) (spatial (G a) x) (B a x) y z = 0 := flat ha hx _
  rw [Green.lich_same f (orth ha hx),flat_lich _ u,project_rough ha hx _ d,
    action_symm ha hx s,action ha hx,tensorLichnerowicz,two_smul,Matrix.add_apply,
    Matrix.add_apply,add_assoc]

theorem principal_lich {I : Type*} [Fintype I] (f : Frame Space4 I)
    (d : ContDiffAt ℝ 2 H x) (s : ∀ᶠ y in 𝓝 x, Mark.Symm (H y)) (i j : Fin 4) :
    principal f (second a H x) (B a x) (basis a i x) (basis a j x) =
      -tensorLichnerowicz a (project a H) x i j := by
  have m : (spatial (G a) x).Metric (B a x) := (regular_EH ha hx).metric
  exact (principal_eq f m (spatial_sym d s) _ _).trans
    (congrArg Neg.neg (project_lich ha hx f d s.self_of_nhds _ _))

end Ricci5.Spatial
