import Ricci5.TensorPoissonLimit
import Ricci5.TensorPoissonProjection
import Ricci5.TensorPoissonWeak

/-! B2, fixed compact fibre. The image of the smooth rough Laplacian
on covariant tensors is exactly the orthogonal complement, on smooth
sections, of its stationary modes. No assumed smooth solvability,
spectral gap or regularity of an unknown weak solution is needed. -/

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

theorem regularity (f : SmoothCcTensor g 0 s) (x : TensorL2 0 s g)
    (hx : ∀ i, -Λ i * cc x i = cc (L f) i) :
    ∃ v : SmoothCcTensor g 0 s, L v = x ∧ Lap v = f := by
  have cauchy (j : ℕ) : CauchySeq (fun n => L (it j (project g s x n))) := by
    cases j with
    | zero => exact (project_l2 g s x).cauchySeq
    | succ k =>
      simp only [iter_project g s f x hx]
      exact (project_l2 g s (L (it k f))).cauchySeq
  obtain ⟨v,hv⟩ := smooth_limit g s (project g s x) x (project_l2 g s x) cauchy
  refine ⟨v,hv,smooth_ext g s _ _ ?_⟩
  intro i
  rw [rawLap_coeff,hv,hx]

/-- Orthogonality to each stationary mode is necessary and sufficient.
The solution selected here is orthogonal to the same modes. -/
theorem solvable_iff (f : SmoothCcTensor g 0 s) :
    (∃ u : SmoothCcTensor g 0 s, Lap u = f) ↔
      ∀ i, Λ i = 0 → cc (L f) i = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ i hi
    rw [rawLap_coeff,hi,neg_zero,zero_mul]
  · intro ortho
    obtain ⟨x,coef⟩ := inverse_l2 g s (L f)
    have h (i : Idx) : -Λ i * cc x i = cc (L f) i := by
      rw [coef]
      by_cases z : Λ i = 0
      · rw [z,neg_zero,zero_mul,ortho i z]
      · exact mul_div_cancel₀ _ (neg_ne_zero.mpr z)
    obtain ⟨v,_,hv⟩ := regularity g s f x h
    exact ⟨v,hv⟩

theorem smooth_bijective (h : KernelFree g s) : Function.Bijective Lap := by
  constructor
  · intro u v e
    apply smooth_ext g s
    intro i
    apply mul_left_cancel₀ (neg_ne_zero.mpr (nonzero_lambda g s h i))
    rw [← rawLap_coeff,← rawLap_coeff,e]
  · intro f
    exact (solvable_iff g s f).mpr fun i z => (nonzero_lambda g s h i z).elim

/-- The rank needed by the axial gauge equation. -/
theorem covector_exists_unique (h : KernelFree g 1) (f : SmoothCcTensor g 0 1) :
    ∃! v : SmoothCcTensor g 0 1, rawTensorConnLapSmooth (I:=I) g 0 1 v = f := by
  obtain ⟨inj,surj⟩ := smooth_bijective g 1 h
  obtain ⟨v,hv⟩ := surj f
  exact ⟨v,hv,fun _ he => inj (he.trans hv.symm)⟩

end Ricci5.TensorPoisson
