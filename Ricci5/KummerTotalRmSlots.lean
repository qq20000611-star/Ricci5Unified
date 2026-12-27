import Ricci5.KummerIntrinsicCurvature
import Ricci5.KummerIntrinsicRegular
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Lowering the coordinate Riemann tensor in the native order of its four arguments -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Filter Topology
namespace Ricci5.TotalRm

open Bundle Manifold Intrinsic
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Matrix
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M]

/-- Local lowered slots are output, input, first direction, second direction.
The intrinsic tensor takes the two directions first and the pairing vector last. -/
def slots : (Fin 4 → Index5) ≃ (Fin 4 → Idx) where
  toFun a := ![order (a 2),order (a 3),order (a 1),order (a 0)]
  invFun b := ![order.symm (b 3),order.symm (b 2),order.symm (b 0),order.symm (b 1)]
  left_inv a := by funext i; fin_cases i <;> simp
  right_inv b := by funext i; fin_cases i <;> simp

variable (g : SmoothRiemannianMetric 𝓘₅ M) (p : M) {x : M}

theorem inverse (m : x ∈ (chartAt Space5 p).source) (i j : Index5) :
    (tile g p (align.symm (chartAt Space5 p x)))⁻¹ i j =
    chartInvGramMatrix g p x (order i) (order j) := by
  rw [tile_inverse,align.apply_symm_apply,ext_symm,(chartAt Space5 p).left_inv m]

theorem weight (m : x ∈ (chartAt Space5 p).source) (a b : Fin 4 → Index5) :
    (∏ k, (tile g p (align.symm (chartAt Space5 p x)))⁻¹ (a k) (b k)) =
    ∏ k, chartInvGramMatrix g p x (slots a k) (slots b k) := by
  simp only [inverse g p m,Fin.prod_univ_four]
  change _ =
    chartInvGramMatrix g p x (order (a 2)) (order (b 2)) *
    chartInvGramMatrix g p x (order (a 3)) (order (b 3)) *
    chartInvGramMatrix g p x (order (a 1)) (order (b 1)) *
    chartInvGramMatrix g p x (order (a 0)) (order (b 0))
  ring

variable [T2Space M]

theorem component (m : x ∈ (chartAt Space5 p).source) (a : Fin 4 → Index5) :
    LocalMetric.lowered (tile g p) (align.symm (chartAt Space5 p x))
        (a 0) (a 1) (a 2) (a 3) =
      metricRm04At g x (fun k => chartBasisVecFiber (I:=𝓘₅) p (slots a k) x) := by
  have k : x ∈ chartLeviCivitaGoodSet (I:=𝓘₅) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source,extChartAt_source]
    exact m
  let f (i : Fin 4) := chartBasisVecFiber (I:=𝓘₅) p (order (a i)) x
  have r : (fun i => chartBasisVecFiber (I:=𝓘₅) p (slots a i) x) =
      vec4 (f 2) (f 3) (f 1) (f 0) := by funext i; fin_cases i <;> rfl
  have h := DifferentialGeometry.leviCivita_contMDiffCovariantDerivativeLocally g
  rw [r,DifferentialGeometry.metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (cov:=LeviCivita g) (hcov:=h)]
  unfold f
  rw [riemannOp_chartBasisVec_alpha_eq g p _ _ _ k,map_sum,← Equiv.sum_comp order,
    LocalMetric.lowered]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul,← chartGramMatrix_apply,Intrinsic.curvature,
    tile,Matrix.of_apply,chartGramOnE,align.apply_symm_apply,ext_symm,
    (chartAt Space5 p).left_inv m,mul_comm]
  rfl

end Ricci5.TotalRm
