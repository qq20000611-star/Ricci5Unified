import Ricci5.KummerPatchRough
import Ricci5.KummerPhysicalHomogeneity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scale factors for a fixed pair of normalized coordinates. A
covector of weight ν is pulled back with factor r^(ν-1), whereas
its rough Laplacian is pulled back with factor r^(ν+1). -/
noncomputable section
open Matrix Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open Ricci5.LocalMetric (RegularAt partial_germ_eq)
open Ricci5.LocalMetric.ShiftedSlice
variable {g h : MetricField} {F : E → E} {x : E} {v : E → E}

open Concentration.Physical

theorem grad_congr {u : E → E} (e : u =ᶠ[𝓝 x] v) :
    gradOne g u x = gradOne g v x := by
  ext i j
  have p : (fun z => u z j) =ᶠ[𝓝 x] (fun z => v z j) :=
    e.mono (fun _ hz => congrFun hz j)
  simp only [gradOne,partial_germ_eq p,connOne,e.eq_of_nhds]

theorem rough_congr {u : E → E} (e : u =ᶠ[𝓝 x] v) :
    roughOne g u x = roughOne g v x := by
  have a : gradOne g u =ᶠ[𝓝 x] gradOne g v :=
    (eventually_eventually_nhds.mpr e).mono fun _ h => grad_congr h
  have b (j k : I) : (fun z => gradOne g u z j k) =ᶠ[𝓝 x] (fun z => gradOne g v z j k) :=
    a.mono fun _ hz => congrArg (fun T : Square => T j k) hz
  funext k
  simp only [roughOne,nablaTensor,partial_germ_eq (b _ _),a.eq_of_nhds]

theorem weighted_rough {r ν : ℝ} {u : E → E} (hr : 0 < r)
    (c : MetricChangeAt (fun y => (r^2) • g y) h F x)
    (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) (F x))
    (e : u =ᶠ[𝓝 x] (r^(ν-1)) • pullForm F v) :
    roughOne g u x = (r^(ν+2-1)) • pullForm F (roughOne h v) x := by
  have m := rough c hv
  rw [rough_smul_metric g _ x (sq_pos_of_pos hr)] at m
  have n := congrArg (fun w : E => (r^2) • w) m
  simp only [smul_inv_smul₀ (pow_ne_zero 2 hr.ne')] at n
  rw [rough_congr e,rough_smul,n,smul_smul]
  have scale : r^(ν-1) * r^2 = r^(ν+2-1) := by
    rw [show ν+2-1=ν-1+2 by ring,Real.rpow_add hr,Real.rpow_two]
  rw [scale]

end Ricci5.Kummer.Schauder.SecondOrder.Change
