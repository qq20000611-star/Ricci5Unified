import Ricci5.KummerA1Integrate

/-! # Scalar integral formulas for time and spatial directions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {D : Set Y} {K : Set P} {f : Y → P → ℝ} {z : Y} {w : P}


theorem Joint.prod (h : Joint D K f) {g : Y → P → ℝ} (p : Joint D K g) :
    Joint D K (fun z u => f z u * g z u) :=
  fun _ e _ j => (h _ e _ j).mul (p _ e _ j)

theorem joint_left {F : Scalar} (h : Smooth D F) (K : Set P) :
    Joint D K (fun z _ => F z) :=
  fun z e u _ => (h _ e).comp (z,u) contDiffAt_fst

theorem joint_right {g : P → ℝ} (h : ContDiff ℝ ∞ g) (D : Set Y) (K : Set P) :
    Joint D K (fun _ u => g u) :=
  fun _ _ _ _ => (h.comp contDiff_snd).contDiffAt

variable [OpenD D]
  [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]

theorem Joint.realSmooth (h : Joint D K f) (k : IsCompact K) :
    Smooth D (fun y => ∫ u in K, f y u ∂μ) :=
  fun _ e => (h.integralSmooth k).contDiffAt ((domain_open _).mem_nhds e)

theorem Joint.pdiff (h : Joint D K f) (k : IsCompact K) (j : z ∈ D) (i : Dir) :
    pd i (fun y => ∫ u in K, f y u ∂μ) z =
      ∫ u in K, pd i (fun y => f y u) z ∂μ := by
  unfold pd
  rw [(h.integralLeft k j).fderiv,ContinuousLinearMap.integral_apply
    (h.dLeft.integrable k j)]
  exact setIntegral_congr_fun k.measurableSet fun _ u => by rw [(h.hasLeft j u).fderiv]

theorem Joint.deriv (h : Joint D K f) (k : IsCompact K) (j : z ∈ D) (i : Dir)
    {g : P → ℝ} (q : ∀ u ∈ K, HasDerivAt (fun t => f (line z (dir i) t) u) (g u) 0) :
    pd i (fun y => ∫ u in K, f y u ∂μ) z = ∫ u in K, g u ∂μ := by
  rw [h.pdiff k j]
  refine setIntegral_congr_fun k.measurableSet fun u e => ?_
  have r := (h.hasLeft j e).comp_hasDerivAt_of_eq 0 (line_diff z (dir i) 0) (by simp)
  rw [pd,(h.hasLeft j e).fderiv]
  exact r.unique (q u e)

end Ricci5.Kummer.AxisChart
