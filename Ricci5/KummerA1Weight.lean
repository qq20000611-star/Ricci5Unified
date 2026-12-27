import Ricci5.KummerA1Axis
import Ricci5.KummerA1IntegralRules
import Ricci5.KummerA2Smoother

/-! # Compact kernels on the backward integration region -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ}


def brick : Set Y := Icc 1 3 ×ˢ Metric.closedBall 0 1

theorem brick_compact : IsCompact brick := isCompact_Icc.prod (isCompact_closedBall _ _)
theorem brick_meas : MeasurableSet brick := brick_compact.measurableSet
theorem brick_time (j : w ∈ brick) : |w.1| ≤ 3 := by
  rw [abs_of_nonneg (zero_le_one.trans j.1.1)]; exact j.1.2
theorem brick_space (j : w ∈ brick) : |sp 0 w| ≤ 1 := by
  exact (sp_le _ _).trans (by simpa [Metric.mem_closedBall] using j.2)

structure Weight (K : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ K
  off : ∀ w ∉ brick, K w = 0

theorem Weight.supp (k : Weight K) : tsupport K ⊆ brick :=
  closure_minimal (fun w j => by by_contra e; exact j (k.off w e)) brick_compact.isClosed

theorem Weight.partial (k : Weight K) (i : Dir) : Weight (pd i K) := by
  refine ⟨smooth_pd k.smooth i,fun w e => ?_⟩
  have g : w ∉ tsupport (fderiv ℝ K) := fun j => e (k.supp (tsupport_fderiv_subset _ j))
  rw [pd,image_eq_zero_of_notMem_tsupport g]; rfl

theorem Weight.mul (k : Weight K) (f : ContDiff ℝ ∞ F) : Weight (K*F) :=
  ⟨k.smooth.mul f,fun w j => by simp [k.off _ j]⟩
theorem Weight.time (k : Weight K) : Weight (K*time) := k.mul contDiff_fst
theorem Weight.sigma (k : Weight K) : Weight (K*sp 0) := k.mul (sp_smooth 0)
theorem Weight.integrable (k : Weight K) : IntegrableOn K brick volume :=
  ContinuousOn.integrableOn_compact brick_compact k.smooth.continuous.continuousOn

theorem bump_weight : Weight bump := by
  refine ⟨bump_smooth,fun w e => ?_⟩
  by_cases j : 1 ≤ ‖w.2‖
  · exact bump_off j
  have p : w.1 ≤ 1 ∨ 3 ≤ w.1 := by
    by_contra! h
    exact e ⟨⟨h.1.le,h.2.le⟩,by simpa [Metric.mem_closedBall] using le_of_not_ge j⟩
  simp [bump,edge_zero p]

def moll : Scalar := fun w => bump w * μ₁⁻¹
theorem moll_weight : Weight moll := bump_weight.mul (F:=fun _ => μ₁⁻¹) contDiff_const
theorem moll_one : ∫ w in brick, moll w = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero moll_weight.off]
  unfold moll
  rw [integral_mul_const,show (∫ w, bump w) = μ₁ from rfl,mul_inv_cancel₀ bump_mass.ne']

end Ricci5.Kummer.AxisChart
