import Ricci5.FlowRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ScalarCoordinates

/-! # Matching the model basis of the intrinsic library with the five coordinate axes -/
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

abbrev Idx := Fin (Module.finrank ℝ Space5)

def order : Index5 ≃ Idx := finCongr (by simp [Space5,Index5])

def align : Space5 ≃L[ℝ] Space5 :=
  ((Pi.basisFun ℝ Index5).equiv (chartModelBasis Space5) order).toContinuousLinearEquiv

def axis (i : Index5) : Space5 := Pi.single i 1

theorem aligned (i : Index5) : align (axis i) = chartModelBasis Space5 (order i) := by
  change ((Pi.basisFun ℝ Index5).equiv (chartModelBasis Space5) order) (Pi.single i 1) = _
  rw [← Pi.basisFun_apply]
  exact Module.Basis.equiv_apply _ _ _ _

theorem expand (x : Space5) : ∑ i, x i • axis i = x := by
  ext j
  simp [axis,Pi.single_apply]

theorem in_basis (x : Space5) :
    ∑ i, (align.symm x) i • chartModelBasis Space5 (order i) = x := by
  simp only [←aligned,←map_smul,←map_sum,expand,ContinuousLinearEquiv.apply_symm_apply]

theorem along (f : Space5 → ℝ) (i : Index5) (x : Space5) :
    LocalMetric.partialDeriv (f ∘ align) i x =
      partialDeriv (order i) f (align x) := by
  rw [LocalMetric.partialDeriv,align.comp_right_fderiv]
  exact congrArg (fderiv ℝ f (align x)) (aligned i)

end Ricci5.Intrinsic
