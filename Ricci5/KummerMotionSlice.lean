import Ricci5.KummerHeatGaugeTime
import Ricci5.RicciChange

/-! # Jacobi fields for time-preserving coordinate maps -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

abbrev Z := ℝ × Space5
abbrev Map := Z → Space5
abbrev Family := ℝ → MetricField

def sl {V : Type*} (f : Z → V) (t : ℝ) (x : Space5) := f (t,x)
def move (F : Map) (z : Z) := (z.1,F z)
def J (F : Map) (z : Z) := jac (sl F z.1) z.2
def dx (i : Index5) (f : Z → ℝ) (z : Z) := ∂₀ (sl f z.1) i z.2
def delta (v : Z) (f : Z → ℝ) (z : Z) := fderiv ℝ f z v
def tau : Z := (1,0)
def ax (i : Index5) : Z := (0,coord i)
def clock (f : Z → ℝ) (z : Z) := deriv (fun s => f (s,z.2)) z.1

variable {f : Z → ℝ} {F : Map} {z : Z}
theorem dx_eq (d : DifferentiableAt ℝ f z) (i : Index5) :
    dx i f z = delta (ax i) f z := by
  have e : HasFDerivAt (sl f z.1) ((fderiv ℝ f z).comp
      ((0 : Space5 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space5))) z.2 :=
    d.hasFDerivAt.comp _ ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))
  rw [dx,partialDeriv,e.fderiv]; rfl

theorem clock_eq (d : DifferentiableAt ℝ f z) :
    clock f z = delta tau f z := by
  have e : HasDerivAt (fun s => f (s,z.2)) (delta tau f z) z.1 :=
    d.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact e.deriv

theorem dx_smooth (d : ContDiffAt ℝ ∞ f z) (i : Index5) :
    ContDiffAt ℝ ∞ (dx i f) z := by
  apply ((d.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=ax i))).congr_of_eventuallyEq
  exact ((d.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun y u => dx_eq (u.differentiableAt (by simp)) _

theorem J_smooth (d : ContDiffAt ℝ ∞ F z) (i j : Index5) :
    ContDiffAt ℝ ∞ (fun u => J F u i j) z :=
  dx_smooth (contDiffAt_pi.mp d i) j

theorem move_smooth (d : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (move F) z :=
  contDiffAt_fst.prodMk d

theorem sl_smooth (d : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (sl F z.1) z.2 :=
  d.comp _ (contDiffAt_const.prodMk contDiffAt_id)

end Ricci5.Motion
