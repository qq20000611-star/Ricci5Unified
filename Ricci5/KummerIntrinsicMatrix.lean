import Ricci5.KummerIntrinsicTile

/-! # Linear conversion of two-tensor components to the preferred chart -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Matrix
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M]

def J : MetricMatrix := Matrix.of fun i j => align.symm (axis j) i

theorem J_eq (x : Space5) : LocalMetric.jac align.symm x = J := by
  ext i j
  have d := (hasFDerivAt_apply (𝕜:=ℝ) i (align.symm x)).comp x
    align.symm.hasFDerivAt
  change fderiv ℝ ((fun y : Space5 => y i) ∘ align.symm) x (axis j) = _
  rw [d.fderiv]
  rfl

theorem J_mul (x : Space5) : J *ᵥ x = align.symm x := by
  have d : align.symm x = ∑ i, x i • align.symm (axis i) := by
    simpa only [map_sum,map_smul] using (congrArg align.symm (expand x)).symm
  rw [d]
  ext j
  simp [Matrix.mulVec,dotProduct,J,mul_comm]

theorem J_inj : Function.Injective (J.mulVec) := by
  intro u v e
  rw [J_mul,J_mul] at e
  exact align.symm.injective e

theorem bilinear (B : Space5 →L[ℝ] Space5 →L[ℝ] ℝ)
    (u v : Space5) {f g : Index5 → Space5} {r s : Index5 → ℝ}
    (h : ∑ i, r i • f i = u) (k : ∑ i, s i • g i = v) :
    B u v = ∑ i, ∑ j, r i * B (f i) (g j) * s j := by
  rw [←h,map_sum,sum_apply,←k]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_apply,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,smul_eq_mul]; ring

def convertMat (A : MetricMatrix) : MetricMatrix := Jᵀ * A * J

theorem convert_entry (A : MetricMatrix) (i j : Index5) :
    convertMat A i j = ∑ k, ∑ l, J k i * A k l * J l j := by
  simp only [convertMat,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem convert_pos {A : MetricMatrix} (h : A.PosDef) : (convertMat A).PosDef := by
  have w := h.conjTranspose_mul_mul_same J_inj
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at w

end Ricci5.Intrinsic
