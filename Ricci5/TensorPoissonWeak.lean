import Ricci5.RoughFredholm
import Ricci5.TensorPoissonModes

/-! A smooth kernel criterion for the unshifted weak problem.
Compactness and the variational identities are supplied by the actual
tensor resolvent for a closed Riemannian manifold. -/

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


/-- Trivial kernel on smooth tensor sections. -/
def KernelFree : Prop := ∀ T : SmoothCcTensor g 0 s, Lap T = 0 → T = 0

theorem nonzero_lambda (h : KernelFree g s) (i : Idx) : Λ i ≠ 0 := by
  intro e
  have z := mode_equation g s i
  rw [e,neg_zero,zero_smul] at z
  exact mode_ne_zero g s i (h _ z)

theorem no_fixed (h : KernelFree g s) (x : TensorL2 0 s g)
    (e : tensorResolventL2 g 0 s x = x) : x=0 := by
  by_contra hx
  let U := tensorResolventEigenspace g 0 s 1
  have mem : x∈U := (mem_tensorResolventEigenspace_iff g 0 s 1 x).mpr (by rw [e,one_smul])
  have ub : U≠⊥ := by
    intro a
    rw [a,Submodule.mem_bot] at mem
    exact hx mem
  let μ : TensorNonzeroResolventEigenvalue g 0 s := ⟨1,ub,one_ne_zero⟩
  letI : FiniteDimensional ℝ U :=
    TensorNonzeroResolventEigenvalue.finiteDimensional_ofCompact hc μ
  letI : Nontrivial U := ⟨⟨⟨x,mem⟩,0,fun a => hx (congrArg Subtype.val a)⟩⟩
  have pos : 0 < Module.finrank ℝ U := Module.finrank_pos
  let i : Idx := ⟨μ,⟨0,pos⟩⟩
  apply nonzero_lambda g s h i
  change tensorLaplacianEigenvalueOf 1 = 0
  norm_num [tensorLaplacianEigenvalueOf]

open RoughFredholm in
theorem weak_inverse (h : KernelFree g s) :
    ∃ G : TensorL2 0 s g →L[ℝ] TensorH1Compl g 0 s, ∀ f u,
      Weak (TensorH1ComplToTensorL2 g 0 s) u f ↔ u = G f :=
  solve (TensorH1ComplToTensorL2 g 0 s) (tensorResolvent g 0 s)
    (tensorResolvent_inner_eq_lpFunctional g 0 s) hc (no_fixed g s h)

end Ricci5.TensorPoisson
