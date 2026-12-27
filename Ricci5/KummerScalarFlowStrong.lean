import Ricci5.KummerHeatGaugeTime
import Ricci5.RicciChange

/-! # Spatial differentiability for the curvature identity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

structure Strong (g : MetricField) (x : Space5) : Prop extends RegularAt g x where
  connection : ∀ i j k, ContDiffAt ℝ 2 (fun y => Γ g y i j k) x

theorem subtract (u : EntryDiff g x) (v : EntryDiff h x) : EntryDiff (fun y => g y - h y) x :=
  fun i j => (u i j).sub (v i j)

theorem d_sub (u : EntryDiff g x) (v : EntryDiff h x) (i : Index5) :
    matD (fun y => g y - h y) i x = matD g i x - matD h i x := by
  ext j k
  exact sub_d (u j k) (v j k) i

theorem r_skew (g : MetricField) (x : Space5) (i j : Index5) :
    R₀ g i j x = -R₀ g j i x := by
  rw [curvatureMatrix_formula,curvatureMatrix_formula]
  abel

theorem c_diff (r : RegularAt g x) (i : Index5) : EntryDiff (C₀ g i) x :=
  fun j k => gamma_diff r j i k

theorem g_diff (r : RegularAt g x) : EntryDiff g x :=
  fun i j => (r.smooth i j).differentiableAt (by norm_num)

namespace Strong
variable (r : Strong g x)
include r

theorem dd (i j : Index5) : EntryDiff (matD (C₀ g i) j) x :=
  fun k l => jet_diff (r.connection k i l) j

theorem mixed (i j k : Index5) :
    matD (matD (C₀ g k) i) j x = matD (matD (C₀ g k) j) i x := by
  ext a b
  exact partials_commute (r.connection a k b) j i

theorem curv (i j : Index5) : EntryDiff (R₀ g i j) x := by
  rw [show R₀ g i j = _ from funext (curvatureMatrix_formula g i j)]
  have v := c_diff r.toRegularAt
  exact subtract ((subtract (r.dd j i) (r.dd i j)).add ((v i).mul (v j))) ((v j).mul (v i))

theorem ric : EntryDiff (ricciMatrix g) x :=
  fun i j => DifferentiableAt.fun_sum (u:=Finset.univ) fun k _ => r.curv k j k i

end Strong

end Ricci5.ScalarFlow
