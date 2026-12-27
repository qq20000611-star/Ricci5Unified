import Ricci5.KummerMotionAdvect
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A compactly supported extension of the spatial velocity germ -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

theorem extend (r : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y) :
    ∃ V : Z → Z, ContDiff ℝ ∞ V ∧ HasCompactSupport (fun x => V x - tau) ∧
      (∀ y, (V y).1 = 1) ∧ ∀ᶠ y in 𝓝 z, (V y).2 = F y := by
  obtain ⟨ε,p,d⟩ := Metric.mem_nhds_iff.mp r
  obtain ⟨χ,c,_,u,v⟩ := exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞))
    (show IsOpen (Metric.ball z (ε/2)) from Metric.isOpen_ball)
    (show IsClosed (Metric.closedBall z (ε/4)) from Metric.isClosed_closedBall)
    (Metric.closedBall_subset_ball (by linarith))
  have b : tsupport χ ⊆ Metric.closedBall z (ε/2) := by
    unfold tsupport; rw [u]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have k : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) b
  refine ⟨fun y => tau + χ y • ((0,F y) : Z),?_,?_,by simp [tau],?_⟩
  · apply contDiff_const.add
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : y ∈ tsupport χ
    · have w : ContDiffAt ℝ ∞ F y := d (Metric.closedBall_subset_ball (by linarith) (b h))
      exact c.contDiffAt.smul (contDiffAt_const.prodMk w)
    apply (contDiffAt_const (c:=(0:Z))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with x a
    simp [show χ x = 0 from a]
  · simp only [add_sub_cancel_left]
    exact k.smul_right
  · filter_upwards [Metric.closedBall_mem_nhds z (show 0 < ε/4 by positivity)] with x a
    simp [tau,(v x).mp a]

end Ricci5.Motion
