import Ricci5.KummerBoltFrameForms
import Ricci5.KummerBoltFrameTangent

/-! # Fréchet derivatives of the stationary and metric radial parameterizations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

def mapped (d : Bool) := encode ∘ point d
def spherical (d : Bool) (a : ℝ) := mapped d ∘ ALE.fromEuler a

theorem map_smooth (h : x ∈ chart 0) (d : Bool) : ContDiffAt ℝ ∞ (mapped d) x :=
  encode.contDiff.contDiffAt.comp x (smooth_point (den_pos h d).ne')

variable [FlatShape] (ha : 0 < a) (h : x ∈ chart a)
include ha h

omit [FlatShape] in
theorem spherical_smooth (d : Bool) : ContDiffAt ℝ ∞ (spherical d a) x :=
  (map_smooth (ALE.from_mem ha h) d).comp x (Spatial.from_smooth ha h)

theorem tangent_curve (d : Bool) (v : Space4) :
    HasDerivAt (fun t : ℝ => point d (ALE.fromEuler a (ray x v t)))
      (vector d (x 0) (ALE.fromEuler a x) (Spatial.θ a x v)) 0 := by
  cases d
  · simp only [point_north,tangent ha h]
    exact eulerPoint_line ha h v
  have e := first_ne (ALE.from_mem ha h)
  rw [point_north] at e
  have l : DifferentiableAt ℂ affineChange (eulerPoint a x) := by
    unfold affineChange
    fun_prop (disch:=assumption)
  have j := eulerPoint_line ha h v
  rw [switch_vector (ALE.from_mem ha h),tangent ha h,point_north]
  have a' : HasFDerivAt affineChange ((fderiv ℂ affineChange (eulerPoint a x)).restrictScalars ℝ)
      (eulerPoint a (x + (0:ℝ) • v)) := by
    simpa only [zero_smul,add_zero] using l.hasFDerivAt.restrictScalars ℝ
  have k := a'.comp_hasDerivAt 0 j
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [(ray_tendsto x v).eventually ((isOpen_chart _).eventually_mem h)] with t m
  rw [switch (ALE.from_mem ha m),point_north]
  rfl

theorem jacobian (d : Bool) (v : Space4) :
    fderiv ℝ (spherical d a) x v =
      encode (vector d (x 0) (ALE.fromEuler a x) (Spatial.θ a x v)) := by
  have e := line ((spherical_smooth ha h d).differentiableAt (by simp)) v
  exact e.unique (encode.hasFDerivAt.comp_hasDerivAt _ (tangent_curve ha h d v))

end Ricci5.BoltFrame
