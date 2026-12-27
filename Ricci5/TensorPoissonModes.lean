import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset

/-! A zero mode of the actual covariant tensor spectral basis solves
the smooth, unshifted connection Laplace equation. -/


noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace Ricci5.TensorPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) (s : ℕ)
local notation "Idx" => DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I:=I) (M:=M) g 0 s
local notation "Λ" => DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda (I:=I) (M:=M)
local notation "hc" => tensorResolventL2_isCompactOperator (I:=I) (M:=M) g 0 s
local notation "cc" => tensorL2Coeff (I:=I) (M:=M) hc
local notation "Lap" => rawTensorConnLapSmooth (I:=I) g 0 s

omit [BoundarylessManifold I M] in
theorem smooth_ext (u v : SmoothCcTensor g 0 s)
    (h : ∀ i, cc (SmoothCcTensor.toL2 u) i = cc (SmoothCcTensor.toL2 v) i) : u=v := by
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  apply (tensorResolventHilbertEigenbasisSigma (I:=I) (M:=M) hc).repr.injective
  ext i
  exact h i

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem mode_coeff (i j : Idx) :
    cc (SmoothCcTensor.toL2 (eigenvectorSmooth g 0 s i)) j = if j=i then 1 else 0 := by
  let b := tensorResolventHilbertEigenbasisSigma (I:=I) (M:=M) hc
  have e : SmoothCcTensor.toL2 (eigenvectorSmooth g 0 s i) = b i := by
    rw [SmoothCcTensor.toL2_apply, eigenvectorSmooth_toL2]
    exact (tensorResolventHilbertEigenbasisSigma_apply hc i).symm
  rw [tensorL2Coeff_eq_inner,e]
  exact (orthonormal_iff_ite.mp b.orthonormal) j i

theorem mode_equation (i : Idx) :
    Lap (eigenvectorSmooth g 0 s i) = (-Λ i) • eigenvectorSmooth g 0 s i := by
  classical
  apply smooth_ext g s
  intro j
  rw [rawLap_coeff,map_smul,tensorL2Coeff_smul,mode_coeff]
  split
  · subst j
    simp
  · simp

omit [BoundarylessManifold I M] in
theorem mode_ne_zero (i : Idx) : eigenvectorSmooth g 0 s i ≠ 0 := by
  classical
  intro e
  have h := mode_coeff g s i i
  rw [e,map_zero,tensorL2Coeff_eq_inner,inner_zero_right,if_pos rfl] at h
  exact zero_ne_one h

end Ricci5.TensorPoisson
