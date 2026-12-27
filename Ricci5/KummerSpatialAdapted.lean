import Ricci5.KummerSpatialMultiply
import Ricci5.EguchiHansonFrameDivergence

/-! # The actual orthonormal frame of the Euler chart as a residual frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

def θ (a : ℝ) := multiply ∘ co a
def G (a : ℝ) := form ∘ metric a
def B (a : ℝ) := sharp ∘ metric a
def C (a : ℝ) := lc (G a) (B a)
def DC (a : ℝ) (x : Space4) := dc (B a x) (spatial (G a) x)
def basis (a : ℝ) (i : Fin 4) (x : Space4) := frameDirection a x i

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem θ_injective : Function.Injective (θ a x) := by
  intro y z e
  have t := congrArg (multiply (co a x)⁻¹) e
  simp only [θ,Function.comp_apply,mulVec_mulVec,nonsing_inv_mul _ (invert ha hx),
    multiply_apply,one_mulVec] at t
  exact t

theorem θ_basis (i : Fin 4) : θ a x (basis a i x) = unit i :=
  adapted_frameDirection ha hx i

theorem expansion (y : Space4) : ∑ i, θ a x y i • basis a i x = y := by
  apply θ_injective ha hx
  simp only [map_sum,map_smul,θ_basis ha hx,expand]

def orth (ha : 0 < a) (hx : x ∈ chart a) : Frame Space4 (Fin 4) where
  e i := basis a i x
  l i := (ContinuousLinearMap.proj i).comp (θ a x)
  expand := expansion ha hx

theorem gram (v w : Space4) : G a x v w = θ a x v ⬝ᵥ θ a x w := by
  rw [G,Function.comp_apply,apply,adapted_metric ha hx,←mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose]
  rfl

theorem length (i : Fin 4) (z : Space4) :
    G a x (basis a i x) z = θ a x z i := by
  rw [gram ha hx,θ_basis ha hx,unit,single_dotProduct,one_mul]

theorem raise (i : Fin 4) : B a x ((orth ha hx).l i) = basis a i x := by
  have e : (orth ha hx).l i = G a x (basis a i x) :=
    ContinuousLinearMap.ext fun v => (length ha hx i v).symm
  rw [e]
  exact (regular_EH ha hx).metric.left _

end Ricci5.Spatial
