import Ricci5.KummerIntrinsicProbe
import Ricci5.ConnectionChange

/-! # Coordinate isometries of class C² and C¹ pulled metrics -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

def pull (h : MetricField) (F : Space5 → Space5) (x : Space5) :=
  (jac F x)ᵀ * h (F x) * jac F x

structure Low (g h : MetricField) (F : Space5 → Space5) (x : Space5) : Prop where
  positive : ∀ᶠ y in 𝓝 x, (g y).PosDef
  target : RegularAt h (F x)
  smooth : ContDiffAt ℝ 2 F x
  metric : g =ᶠ[𝓝 x] fun y => (jac F y)ᵀ * h (F y) * jac F y

theorem Low.near (c : Low g h F x) : ∀ᶠ y in 𝓝 x, Low g h F y := by
  filter_upwards [eventually_eventually_nhds.mpr c.positive,
    c.smooth.continuousAt.eventually c.target.near, c.smooth.eventually (by norm_num),
    eventually_eventually_nhds.mpr c.metric] with y hs ht hf he
  exact ⟨hs,ht,hf,he⟩

theorem Low.pos (c : Low g h F x) : (g x).PosDef := c.positive.self_of_nhds

theorem Low.jac_unit (c : Low g h F x) : IsUnit (jac F x).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply c.pos.det_pos.ne'
  rw [c.metric.eq_of_nhds, Matrix.det_mul, hz, mul_zero]

theorem jac_one (d : ContDiffAt ℝ 2 F x) (i j : Index5) :
    ContDiffAt ℝ 1 (fun y => jac F y i j) x :=
  partial_contDiff (n:=2) (contDiffAt_pi.mp d i) (by decide) j

theorem Low.one (c : Low g h F x) (i j : Index5) : ContDiffAt ℝ 1 (fun y => g y i j) x := by
  refine ContDiffAt.congr_of_eventuallyEq (f:=fun y => pull h F y i j) ?_
    (c.metric.mono fun _ e => congrArg (fun B : MetricMatrix => B i j) e)
  simp only [pull, Matrix.mul_apply, Matrix.transpose_apply]
  refine ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
    (jac_one c.smooth l i).mul ?_).mul (jac_one c.smooth k j)
  exact ((c.target.smooth l k).comp _ c.smooth).of_le (by norm_num)

theorem Low.diff (c : Low g h F x) : EntryDiff g x :=
  fun i j => (c.one i j).differentiableAt (by norm_num)

end Ricci5.Intrinsic
