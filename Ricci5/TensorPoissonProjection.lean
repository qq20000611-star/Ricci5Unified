import Ricci5.TensorPoissonModes
import Ricci5.TensorPoissonCoefficients

/-! Finite spectral projections. The connection Laplacian commutes
with projection and its action on coefficients is exact. -/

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


local notation "L" => SmoothCcTensor.toL2 (g:=g) (r:=0) (s:=s)
local notation "it" => rawTensorConnLapIter (I:=I) g 0 s

def project (x : TensorL2 0 s g) (n : ℕ) : SmoothCcTensor g 0 s :=
  ∑ i ∈ cutoff g s n, cc x i • eigenvectorSmooth g 0 s i

omit [BoundarylessManifold I M] in
theorem project_l2 (x : TensorL2 0 s g) :
    Tendsto (fun n => L (project g s x n)) atTop (𝓝 x) := by
  classical
  let b := tensorResolventHilbertEigenbasisSigma (I:=I) (M:=M) hc
  have h : Tendsto (fun F : Finset Idx => ∑ i ∈ F, b.repr x i • b i) atTop (𝓝 x) :=
    b.hasSum_repr x
  refine (h.comp (cutoff_exhausts g s)).congr (fun n => ?_)
  simp only [Function.comp_apply,project,map_sum,map_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : L (eigenvectorSmooth g 0 s i) = b i := by
    rw [SmoothCcTensor.toL2_apply,eigenvectorSmooth_toL2]
    exact (tensorResolventHilbertEigenbasisSigma_apply hc i).symm
  rw [e]
  rfl

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem project_coeff (x : TensorL2 0 s g) (n : ℕ) (i : Idx) :
    cc (L (project g s x n)) i = if i ∈ cutoff g s n then cc x i else 0 := by
  rw [project, map_sum, tensorL2Coeff_eq_inner, inner_sum]
  simp only [← tensorL2Coeff_eq_inner,map_smul,tensorL2Coeff_smul,mode_coeff]
  simp [mul_ite]

theorem iter_coeff (j : ℕ) (u : SmoothCcTensor g 0 s) (i : Idx) :
    cc (L (it j u)) i = (-Λ i)^j * cc (L u) i := by
  induction j with
  | zero => rw [rawTensorConnLapIter_zero,pow_zero,one_mul]
  | succ j ih =>
    rw [rawTensorConnLapIter_succ,rawLap_coeff,ih,pow_succ']
    exact (mul_assoc _ _ _).symm

theorem iter_project (f : SmoothCcTensor g 0 s) (x : TensorL2 0 s g)
    (hx : ∀ i, -Λ i * cc x i = cc (L f) i) (n j : ℕ) :
    it (j+1) (project g s x n) = project g s (L (it j f)) n := by
  classical
  apply smooth_ext g s
  intro i
  rw [iter_coeff,project_coeff,project_coeff,iter_coeff,pow_succ]
  split
  · rw [mul_assoc,hx]
  · rw [mul_zero]

end Ricci5.TensorPoisson
