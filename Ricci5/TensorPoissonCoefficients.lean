import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit

/-! L² inversion on the complement of the stationary modes. For a
fixed compact manifold the subspace with eigenvalues below 1 is
finite dimensional. No scale-independent gap is asserted here. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace Ricci5.TensorPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless]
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


def cutoff (n : ℕ) : Finset Idx :=
  (tensorEigenIdx_one_add_lambda_lt_finite g 0 s ((n:ℝ)+1)).toFinset

theorem cutoff_mem (i : Idx) (n : ℕ) :
    i ∈ cutoff g s n ↔ 1 + Λ i < (n:ℝ)+1 := Set.Finite.mem_toFinset _

theorem cutoff_exhausts : Tendsto (cutoff g s) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro m n h i hi
    exact (cutoff_mem g s i n).mpr (((cutoff_mem g s i m).mp hi).trans_le
      (add_le_add (Nat.cast_le.mpr h) le_rfl))
  · intro i
    obtain ⟨n,hn⟩ := exists_nat_gt (Λ i)
    exact ⟨n,(cutoff_mem g s i n).mpr (by linarith)⟩

theorem inverse_l2 (f : TensorL2 0 s g) :
    ∃ u : TensorL2 0 s g, ∀ i, cc u i = cc f i / (-Λ i) := by
  classical
  let a (i : Idx) := cc f i / (-Λ i)
  let b (i : Idx) := if i ∈ cutoff g s 1 then (a i)^2 else 0
  have fin : Summable b :=
    summable_of_ne_finset_zero (s:=cutoff g s 1) fun i hi => ite_eq_right hi
  have sum : Summable (fun i => (a i)^2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_
      ((tensorL2Coeff_summable_sq hc f).add fin)
    intro i
    by_cases h : i ∈ cutoff g s 1
    · simp only [b,ite_eq_left h,Pi.add_apply]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · have p := mt (cutoff_mem g s i 1).mpr h
      rw [Nat.cast_one] at p
      have lo : 1≤Λ i := by linarith
      simp only [b,ite_eq_right h,Pi.add_apply,add_zero,a,div_pow,neg_sq]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ lo)
  let v : TensorHs (I:=I) (M:=M) g 0 s 0 := ⟨a,by
    simpa only [tensorSobolevWeight,Real.rpow_zero,one_mul] using sum⟩
  refine ⟨tensorHsToL2 hc (le_refl (0:ℝ)) v,fun i => ?_⟩
  exact tensorHsToL2_tensorL2Coeff (le_refl (0:ℝ)) v i

end Ricci5.TensorPoisson
