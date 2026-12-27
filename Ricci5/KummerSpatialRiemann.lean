import Ricci5.KummerSpatialHessian
import Ricci5.KummerB4CurvaturePair

/-! # Curvature conjugation on every Euler chart, without a tensoriality assumption -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

open LocalMetric (connectionCurvatureMatrix gammaMatrix connectionCurvatureMatrix_gamma)

def Rm (a : ℝ) (x : Space4) (u v w : Space4) :=
  riem (spatial (G a) x) (B a x) v w u

theorem Rm_add (a : ℝ) (x u v w e : Space4) :
    Rm a x u v (w+e) = Rm a x u v w + Rm a x u v e := by
  simp only [Rm,riem,curve_apply,map_add]
  abel

theorem Rm_mul (a r : ℝ) (x u v w : Space4) :
    Rm a x u v (r • w) = r • Rm a x u v w := by
  simp only [Rm,riem,curve_apply,map_smul,smul_sub,smul_add]

def curvatureMap (a : ℝ) (x u v : Space4) :=
  bundle (Rm a x u v) (Rm_add a x u v) (fun r => Rm_mul a r x u v)

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem curvature_units (i j : Fin 4) :
    curvatureMap a x (unit i) (unit j) =
    multiply (connectionCurvatureMatrix (gammaMatrix (metric a)) x i j) := by
  have l : ∀ᶠ z in 𝓝 x, Regular (form ∘ metric a) (sharp ∘ metric a) z :=
    ((isOpen_chart a).eventually_mem hx).mono fun _ m => regular_EH ha m
  apply ext
  intro k
  funext r
  rw [multiply_unit,connectionCurvatureMatrix_gamma]
  exact riemann l r k i j

theorem curvature_push (i j k : Fin 4) :
    θ a x (Rm a x (unit i) (unit j) (basis a k x)) =
      multiply (FrameJet.push (co a x) (Rframe a (x 0)) i j) (unit k) := by
  have l : co a x * connectionCurvatureMatrix (gammaMatrix (metric a)) x i j =
      FrameJet.push (co a x) (Rframe a (x 0)) i j * co a x := by
    rw [FrameJet.push_curvature ha hx,FrameJet.conn,curvature_form_matrix ha hx.1]
    exact riemann_in_adapted_frame ha hx i j
  change multiply (co a x) (curvatureMap a x (unit i) (unit j) (basis a k x)) = _
  rw [curvature_units ha hx,multiply_product,l,←multiply_product]
  exact congrArg _ (θ_basis ha hx k)

end Ricci5.Spatial
