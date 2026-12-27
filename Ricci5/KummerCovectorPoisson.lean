import Ricci5.TensorPoissonPairing
import Ricci5.TensorPoissonSolvable
import Ricci5.KummerBundledMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2 on each actual Kummer background. Orthogonality gives a
unique smooth solution with the standard orthogonality constraint,
even when one does not assume injectivity of the smooth operator. -/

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

def Perp (f : SmoothCcTensor g 0 s) : Prop :=
  ∀ w : SmoothCcTensor g 0 s, Lap w = 0 → ⟪L w,L f⟫_ℝ = 0

theorem range_iff_perp (f : SmoothCcTensor g 0 s) :
    (∃ u : SmoothCcTensor g 0 s, Lap u = f) ↔ Perp g s f := by
  constructor
  · rintro ⟨u,rfl⟩ w hw
    rw [self_adjoint,hw,map_zero,inner_zero_left]
  · intro h
    apply (solvable_iff g s f).mpr
    intro i hi
    rw [mode_pair]
    apply h
    rw [mode_equation,hi,neg_zero,zero_smul]

theorem unique_perp (f : SmoothCcTensor g 0 s) (hf : Perp g s f) :
    ∃! u : SmoothCcTensor g 0 s, Lap u = f ∧ Perp g s u := by
  have zero := (solvable_iff g s f).mp ((range_iff_perp g s f).mpr hf)
  obtain ⟨x,coef⟩ := inverse_l2 g s (L f)
  have eq (i : Idx) : -Λ i * cc x i = cc (L f) i := by
    rw [coef]
    by_cases z : Λ i = 0
    · rw [z,neg_zero,zero_mul,zero i z]
    · exact mul_div_cancel₀ _ (neg_ne_zero.mpr z)
  obtain ⟨v,hv,ev⟩ := regularity g s f x eq
  have vc (i : Idx) (z : Λ i=0) : cc (L v) i = 0 := by
    rw [hv,coef,z,neg_zero,div_zero]
  have pv := (range_iff_perp g s v).mp ((solvable_iff g s v).mpr vc)
  refine ⟨v,⟨ev,pv⟩,?_⟩
  rintro w ⟨ew,pw⟩
  apply smooth_ext g s
  intro i
  by_cases z : Λ i = 0
  · rw [vc i z]
    exact (solvable_iff g s w).mp ((range_iff_perp g s w).mpr pw) i z
  · apply mul_left_cancel₀ (neg_ne_zero.mpr z)
    rw [← rawLap_coeff,← rawLap_coeff,ew,ev]

end Ricci5.TensorPoisson

namespace Ricci5.Kummer.RealGeometry
open Ricci5.TensorPoisson
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

abbrev Covector (P : BackgroundScale) := SmoothCcTensor (smoothMetric P) 0 1

def rough (P : BackgroundScale) (v : Covector P) : Covector P :=
  rawTensorConnLapSmooth (I:=realModel) (smoothMetric P) 0 1 v

theorem covector_range (P : BackgroundScale) (f : Covector P) :
    (∃ v : Covector P, rough P v = f) ↔
      ∀ w : Covector P, rough P w = 0 →
        ⟪SmoothCcTensor.toL2 w,SmoothCcTensor.toL2 f⟫_ℝ = 0 :=
  range_iff_perp (smoothMetric P) 1 f

theorem covector_normalized (P : BackgroundScale) (f : Covector P)
    (hf : Perp (smoothMetric P) 1 f) :
    ∃! v : Covector P, rough P v = f ∧ Perp (smoothMetric P) 1 v :=
  unique_perp (smoothMetric P) 1 f hf

theorem covector_solve (P : BackgroundScale) (h : ∀ w : Covector P, rough P w = 0 → w=0)
    (f : Covector P) : ∃! v : Covector P, rough P v = f :=
  covector_exists_unique (smoothMetric P) h f

end Ricci5.Kummer.RealGeometry
