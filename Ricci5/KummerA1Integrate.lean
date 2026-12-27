import Ricci5.KummerA1Joint

/-! # Differentiation on a compact parameter set up to every order -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Set Y} {K : Set P} {f : Y → P → V} {z : Y} {w : P}
  [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]


theorem Joint.integrable (h : Joint D K f) (k : IsCompact K) (j : z ∈ D) :
    IntegrableOn (f z) K μ := ContinuousOn.integrableOn_compact k (h.cont j)

variable [OpenD D]

theorem Joint.integralLeft (h : Joint D K f) (k : IsCompact K) (j : z ∈ D) :
    HasFDerivAt (fun y => ∫ u in K, f y u ∂μ) (∫ u in K, leftDiff f z u ∂μ) z := by
  obtain ⟨r,d,g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((domain_open _).mem_nhds j)
  obtain ⟨C,c⟩ := ((isCompact_closedBall z r).prod k).exists_bound_of_continuousOn
    (h.dLeft.contProd g)
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using k.measure_lt_top (μ:=μ)⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=f) (F':=leftDiff f) (bound:=fun _ => C) (Metric.closedBall_mem_nhds z d) _
    (h.integrable k j) (h.dLeft.integrable k j).aestronglyMeasurable _ (integrable_const _)
  · filter_upwards [ae_restrict_mem k.measurableSet] with u e y v
    exact h.hasLeft (g v) e
  · filter_upwards [(domain_open D).mem_nhds j] with x e
    exact (h.integrable k e).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem k.measurableSet] with u e y v
    exact c (y,u) ⟨v,e⟩

theorem Joint.integralFinite (h : Joint D K f) (k : IsCompact K) (n : ℕ) :
    ContDiffOn ℝ n (fun y => ∫ u in K, f y u ∂μ) D := by
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ e => (h.integralLeft (μ:=μ) k e).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (domain_open _)]
    refine ⟨fun _ j => (h.integralLeft (μ:=μ) k j).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (ih h.dLeft).congr fun _ e => (h.integralLeft k e).fderiv

theorem Joint.integralSmooth (h : Joint D K f) (k : IsCompact K) :
    ContDiffOn ℝ ∞ (fun y => ∫ u in K, f y u ∂μ) D :=
  contDiffOn_infty.mpr (h.integralFinite k)

end Ricci5.Kummer.AxisChart
