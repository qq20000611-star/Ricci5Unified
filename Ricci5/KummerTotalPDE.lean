import Ricci5.KummerTotalPDERicci
import Ricci5.KummerTotalPDEGerm

/-! # Intrinsic Ricci evolution from a compatible coordinate flow -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalPDE

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold Matrix
open Intrinsic
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M] [T2Space M]

abbrev Form := Space5 →L[ℝ] Space5 →L[ℝ] ℝ

theorem bilinear_derivative {T t : ℝ} (H : ℝ → Form) (B : Form)
    (d : ∀ i j, HasDerivWithinAt (fun s => H s (axis i) (axis j))
      (-2 * B (axis i) (axis j)) (Ico 0 T) t) (v w : Space5) :
    HasDerivWithinAt (fun s => H s v w) (-2 * B v w) (Ico 0 T) t := by
  have e : (fun s => H s v w) =
      fun s => ∑ i, ∑ j, v i * H s (axis i) (axis j) * w j :=
    funext fun s => bilinear (H s) v w (expand v) (expand w)
  rw [e,bilinear B v w (expand v) (expand w)]
  simp only [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  convert ((d i j).const_mul (v i)).mul_const (w j) using 1
  ring

section
variable {T t : ℝ} (g : ChartRicciFlow M T) (G : ℝ → SmoothRiemannianMetric 𝓘₅ M)
    (e : ∀ t ∈ Ico 0 T, ∀ p : M, EqOn (read (G t) p) (g.metric p t) (chartAt Space5 p).target)
include e

theorem in_frame (k : t ∈ Ico 0 T) (x : M) (v w : Space5) :
    HasDerivWithinAt (fun s => form (G s) x x v w)
      (-2 * expression (G t) x x v w) (Ico 0 T) t := by
  apply bilinear_derivative (fun s => form (G s) x x) (expression (G t) x x)
  intro i j
  have d := chart_derivative g x (fun s => read (G s) x) (fun s h => e s h x) k
    (mem_chart_target Space5 x) i j
  simp only [expression_chart _ _ (mem_chart_source Space5 x),read_eq,
    (chartAt Space5 x).left_inv (mem_chart_source Space5 x)] at d
  exact d

theorem evolution_including_initial (k : t ∈ Ico 0 T) (x : M) (v w : TangentSpace 𝓘₅ x) :
    HasDerivWithinAt (fun s => (G s).inner x v w)
      (-2 * ricciTensor (I:=𝓘₅) (G t) x v w) (Ico 0 T) t := by
  let U := trivializationAt Space5 (TangentSpace 𝓘₅) x
  have p (u : TangentSpace 𝓘₅ x) : back x x (U.continuousLinearMapAt ℝ x u) = u :=
    U.symmL_continuousLinearMapAt (base x (mem_chart_source Space5 x)) u
  have d := in_frame g G e k x (U.continuousLinearMapAt ℝ x v) (U.continuousLinearMapAt ℝ x w)
  simpa only [form,expression,ContinuousLinearMap.bilinearComp_apply,p] using d

end

theorem evolution [CompactSpace M] {T : ℝ} (g : ChartRicciFlow M T)
    (G : ℝ → SmoothRiemannianMetric 𝓘₅ M)
    (e : ∀ t ∈ Ico 0 T, ∀ p : M, EqOn (read (G t) p) (g.metric p t) (chartAt Space5 p).target)
    {t : ℝ} (k : t ∈ Ioo 0 T) (x : M) (v w : TangentSpace 𝓘₅ x) :
    HasDerivWithinAt (fun s => (G s).inner x v w)
      (-2 * ricciTensor (I:=𝓘₅) (G t) x v w) (Ico 0 T) t :=
  evolution_including_initial g G e ⟨k.1.le,k.2⟩ x v w

end Ricci5.TotalPDE
