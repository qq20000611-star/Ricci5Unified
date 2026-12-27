import Ricci5.KummerPatchGrad
import Ricci5.KummerPatchNabla
import Ricci5.KummerPatchHomothety
import Ricci5.KummerFrameTrace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Naturality of the rough Laplacian on one-forms under a nonlinear
change of coordinates. Only the germs at corresponding points enter. -/
noncomputable section
open Matrix Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open Ricci5.LocalMetric (RegularAt partial_germ_eq)
open Ricci5.LocalMetric.ShiftedSlice
variable {g h : MetricField} {F : E → E} {x : E} {v : E → E}

theorem second (c : MetricChangeAt g h F x)
    (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) (F x)) (i j k : I) :
    nablaTensor g (gradOne g (pullForm F v)) x i j k =
      Frame.three (jac F x) (nablaTensor h (gradOne h v) (F x)) i j k := by
  have e : gradOne g (pullForm F v) =ᶠ[𝓝 x]
      fun y => (jac F y)ᵀ * gradOne h v (F y) * jac F y := by
    have hs := eventually_all.mpr fun j => (hv j).eventually (by decide)
    filter_upwards [c.near,c.smooth.continuousAt.eventually hs] with y hy hd
    exact first hy (fun j => (hd j).differentiableAt (by norm_num))
  have p := e.mono (fun z hz => congrArg (fun A : Square => A j k) hz)
  rw [← nabla c (A:=gradOne h v) (grad_diff (b:=v) c.target hv)]
  rw [nablaTensor,nablaTensor,partial_germ_eq p,e.eq_of_nhds]

theorem rough (c : MetricChangeAt g h F x)
    (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) (F x)) :
    roughOne g (pullForm F v) x = pullForm F (roughOne h v) x := by
  funext k
  rw [roughOne]
  simp only [second c hv,c.metric.eq_of_nhds]
  exact Frame.contract_three c.jac_unit (h (F x)) (nablaTensor h (gradOne h v) (F x)) k

end Ricci5.Kummer.Schauder.SecondOrder.Change
