import Ricci5.KummerBoltColumnsFrame
import Ricci5.EguchiHansonModeSpace

/-! # Conversion between the open cylinder and the regular Euler region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltColumns

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open scoped Quaternion RealInnerProductSpace
open Matrix
open scoped Matrix.Norms.Elementwise
variable {ψ r : ℝ} {x y : Space4} {z : EulerShell} {v : OpenChart} {A : Mat4}

def atBox (v : OpenChart) : EulerShell := (distanceR 1 v,v.val.2)
def point (v : OpenChart) := coords (atBox v)

theorem inside (v : OpenChart) : atBox v ∈ regularBox 1 :=
  ⟨distanceR_gt one_pos v,v.property.2⟩

theorem mem (v : OpenChart) : point v ∈ chart 1 := coords_chart (inside v)

theorem circle (v : OpenChart) : toOpen one_pos (atBox v) = v := by
  ext1
  rw [toOpen_eq one_pos (inside v)]
  exact Prod.ext (shrink_radial one_pos v.property.1) rfl

theorem coords_box (h : z ∈ regularBox 1) : atBox (toOpen one_pos z) = z := by
  unfold atBox
  rw [distanceR_pull one_pos h,toOpen_eq one_pos h]
  rfl

theorem cont : Continuous point := by
  have l := radius_cont (a:=1) one_pos
  have a : Continuous atBox := l.prodMk (continuous_subtype_val.snd)
  refine (show Continuous coords by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [coords] <;> fun_prop).comp a

def field (F : Space4 → Mat4) (v : OpenChart) := pack (point v 3) (F (point v))

theorem recover (F : Space4 → Mat4) (h : z ∈ regularBox 1) :
    sliceMatrix one_pos (field F) (coords z) = F (coords z) := by
  change adaptedEntries (coords z 3) (field F (toOpen one_pos z)) = _
  rw [field,point,coords_box h,unpack]

theorem germ (F : Space4 → Mat4) (h : z ∈ regularBox 1) :
    sliceMatrix one_pos (field F) =ᶠ[𝓝 (coords z)] F := by
  have c : Continuous euler := by unfold euler; fun_prop
  have e : euler (coords z) ∈ regularBox 1 := h
  filter_upwards [c.continuousAt.eventually ((open_box 1).eventually_mem e)] with w m
  have u : coords (euler w) = w := by funext i; fin_cases i <;> rfl
  simpa only [u] using recover F m

end Ricci5.BoltColumns
