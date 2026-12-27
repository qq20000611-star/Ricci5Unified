import Ricci5.TensorPoissonModes
import Ricci5.RoughFredholm

/-! The variational equation and its relation to the smooth connection
Laplacian. In particular the sign in the two conventions agrees. -/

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
local notation "J" => TensorH1ComplToTensorL2 g 0 s
local notation "incl" => smoothToTensorH1Compl g 0 s

theorem green (u : SmoothCcTensor g 0 s) (v : TensorH1Compl g 0 s) :
    ⟪incl ⟨u⟩,v⟫_ℝ = ⟪L u, J v⟫_ℝ - ⟪L (Lap u), J v⟫_ℝ := by
  rw [inner_smoothToTensorH1Compl_eq_l2_oneMinusConnLap_of_green g s
    (loweringIntertwiner g s)]
  change ⟪L (u-Lap u),J v⟫_ℝ = _
  rw [map_sub,inner_sub_left]

theorem smooth_weak (u : SmoothCcTensor g 0 s) :
    RoughFredholm.Weak J (incl ⟨u⟩) (L (Lap u)) := by
  intro v
  have e : J (incl ⟨u⟩) = L u :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 s ⟨u⟩
  rw [green,e,real_inner_comm (J v) (L u),real_inner_comm (J v) (L (Lap u))]
  ring

theorem self_adjoint (u v : SmoothCcTensor g 0 s) :
    ⟪L u,L (Lap v)⟫_ℝ = ⟪L (Lap u),L v⟫_ℝ := by
  have a := green g s u (incl ⟨v⟩)
  have b := green g s v (incl ⟨u⟩)
  have e (w : SmoothCcTensor g 0 s) : J (incl ⟨w⟩) = L w :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 s ⟨w⟩
  rw [e] at a
  rw [e,← real_inner_comm (incl ⟨v⟩) (incl ⟨u⟩),← real_inner_comm (L v) (L u),
    ← real_inner_comm (L (Lap v)) (L u)] at b
  linarith only [a,b]

theorem mode_pair (u : SmoothCcTensor g 0 s) (i : Idx) :
    cc (L u) i = ⟪L (eigenvectorSmooth g 0 s i),L u⟫_ℝ := by
  rw [tensorL2Coeff_eq_inner, tensorResolventHilbertEigenbasisSigma_apply,
    SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply,eigenvectorSmooth_toL2]

end Ricci5.TensorPoisson
