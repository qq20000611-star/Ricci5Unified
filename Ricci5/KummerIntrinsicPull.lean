import Ricci5.KummerIntrinsicLow

/-! # Positivity and two continuous derivatives after a regular reparametrization -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

theorem pull_change (d : ContDiffAt ℝ 3 P x) (k : RegularAt h (P x))
    (e : IsUnit (jac P x).det) : MetricChangeAt (pull h P) h P x := by
  refine ⟨⟨?_,?_⟩,k,d,.rfl⟩
  · have s : ContDiffAt ℝ 2 (fun y => (jac P y).det) x := by
      simp_rw [Matrix.det_apply']
      exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
        (contDiffAt_prod fun i _ => jac_smooth d (σ i) i)
    filter_upwards [s.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp e),
      d.continuousAt.eventually k.positive] with y n p
    have a : Function.Injective (jac P y).mulVec := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr n))
    have b : (jac P y)ᴴ = (jac P y)ᵀ := by ext i j; simp
    simpa only [pull,b] using! p.conjTranspose_mul_mul_same a
  · intro i j
    simp only [pull, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun r _ =>
      (jac_smooth d r i).mul ((k.smooth r l).comp _ (d.of_le (by norm_num)))).mul
        (jac_smooth d l j)

theorem low_of_change (c : MetricChangeAt g h F x) : Low g h F x :=
  ⟨c.source.positive,c.target,c.smooth.of_le (by norm_num),c.metric⟩

end Ricci5.Intrinsic
