import Ricci5.KummerSpatialRiemann

/-! # Recovery of all four curvature slots in the orthonormal frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

theorem expand_Rm (a : ℝ) (x u v w : Space4) :
    Rm a x u v w = ∑ i, u i • ∑ j, v j • Rm a x (unit i) (unit j) w := by
  have j (p : Space4) :
      Rm a x p v w = ∑ j, v j • Rm a x p (unit j) w := by
    have e := congrArg (riem (spatial (G a) x) (B a x) p w) (expand v)
    simp only [map_sum,map_smul] at e
    simp only [Rm,skew₁ _ _ p,smul_neg,Finset.sum_neg_distrib,e]
  have e := congrArg (riem (spatial (G a) x) (B a x) v w) (expand u)
  simp only [map_sum,map_smul] at e
  exact e.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (u i • ·) (j _))

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem curvature_basis (i j k l : Fin 4) :
    θ a x (Rm a x (basis a i x) (basis a j x) (basis a k x)) l = Rframe a (x 0) i j l k := by
  have e := congrArg (fun A : Mat4 => A l k) (FrameJet.recover ha hx (Rframe a (x 0)) i j)
  rw [expand_Rm]
  simp only [map_sum,map_smul,curvature_push ha hx,Finset.sum_apply,Pi.smul_apply,
    multiply_unit]
  simpa only [Matrix.sum_apply,Matrix.smul_apply] using! e

theorem lower_basis (i j k l : Fin 4) :
    G a x (Rm a x (basis a i x) (basis a j x) (basis a k x)) (basis a l x) =
      Rframe a (x 0) i j l k := by
  rw [gram ha hx,θ_basis ha hx,unit,dotProduct_single,mul_one,curvature_basis ha hx]

end Ricci5.Spatial
