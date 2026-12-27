import Ricci5.KummerFluidTarget

/-! # The intrinsic coordinate law lifts to a genuine local pullback -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer.Residual (Form Jet Sharp spatial Frame Pullback Regular ricci ricciForm)
open Kummer.AxisHeat (Ix)
open Canvas (Room frame recenter)
open BaseMetric (tangent)
open LocalMetric Matrix
variable {g h : MetricField} {φ : Space5 → Space5} {x : Space5} {p : Room} {o : ℝ}

theorem pull_source {G : Room → Form Room}
    (m : Intrinsic.Low g h φ (tangent (recenter o p)))
    (e : G =ᶠ[𝓝 p] fun q => Relabel.twist tangent (Spatial.form (g (tangent (recenter o q))))) :
    Pullback (lift o φ) (field h) G p := by
  have c : ContinuousAt (fun q => tangent (recenter o q)) p := by
    unfold recenter
    fun_prop
  filter_upwards [c.eventually m.near,e] with q d r
  have u := d.smooth.differentiableAt (by norm_num)
  intro v w
  rw [r,Relabel.twist_apply,d.metric.eq_of_nhds,pull_matrix u]
  change _ = Spatial.form (h (tangent (lift o φ q)))
    (tangent (fderiv ℝ (lift o φ) q v)) (tangent (fderiv ℝ (lift o φ) q w))
  rw [lift_deriv u,lift_deriv u,lift,tangent.apply_symm_apply]

theorem field_symm (d : RegularAt g (tangent p)) :
    ∀ᶠ t in 𝓝 p, ∀ y r, field g t y r = field g t r y := by
  filter_upwards [tangent.continuousAt.eventually d.positive] with t m
  exact fun y r => Spatial.symm m (tangent y) (tangent r)

theorem field_smooth (d : RegularAt g (tangent p)) :
    ContDiffAt ℝ 2 (field g) p := Relabel.smooth (Spatial.smooth d.smooth)

end Ricci5.Fluid
