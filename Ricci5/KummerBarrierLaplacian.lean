import Ricci5.KummerBarrierComparison
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Maximum and linearity of the intrinsic Laplacian at spatial C² regularity -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T t C K : ℝ} {D : RealTimeInterval} {x : M} {f : M → ℝ}
  {G : MetricConnectionFamily (I:=I) (M:=M) ℝ}

theorem nonpos (h : ContMDiff I 𝓘(ℝ) 2 f) (k : IsMaxOn f univ x) :
    laplacianAt G t f x ≤ 0 := by
  have d := h.mdifferentiable (by norm_num)
  exact laplacianAt_nonpos_at_spatial_max_of_isInteriorPoint G t
    (Eventually.of_forall (fun _ => k (mem_univ _)))
    BoundarylessManifold.isInteriorPoint (d x) (Eventually.of_forall d)
    ((gradientFun_contMDiffAt_one _ (h x)).mdifferentiableAt (by norm_num))

omit [I.Boundaryless] in
theorem scaled {g : M → ℝ} (h : ContMDiff I 𝓘(ℝ) 2 f)
    (k : ContMDiff I 𝓘(ℝ) 2 g) (A : ℝ) :
    laplacianAt G t (fun y => f y + A*g y) x =
      laplacianAt G t f x + A * laplacianAt G t g x := by
  have e : ContMDiff I 𝓘(ℝ) 2 (A • g) := contMDiff_const.mul k
  rw [←laplacianAt_smul G t A (k.mdifferentiable (by norm_num))
    ((gradientFun_contMDiffAt_one _ (k x)).mdifferentiableAt (by norm_num))]
  exact laplacianAt_add G t (h.mdifferentiable (by norm_num)) (e.mdifferentiable (by norm_num))
    ((gradientFun_contMDiffAt_one _ (h x)).mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one _ (e x)).mdifferentiableAt (by norm_num))

theorem negative (h : ContMDiff I 𝓘(ℝ) 2 f) (k : IsMaxOn (fun y => -f y) univ x) :
    0 ≤ laplacianAt G t f x := by
  have e : ContMDiff I 𝓘(ℝ) 2 ((-1:ℝ) • f) := contMDiff_const.mul h
  have w := nonpos (G:=G) (t:=t) e (x:=x) (by rw [neg_one_smul]; exact k)
  rw [laplacianAt_smul G t _ (h.mdifferentiable (by norm_num))
    ((gradientFun_contMDiffAt_one _ (h x)).mdifferentiableAt (by norm_num))] at w
  linarith

end Ricci5.Barrier
