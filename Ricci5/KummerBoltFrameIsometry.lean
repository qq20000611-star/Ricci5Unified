import Ricci5.KummerBoltFramePull

/-! # The genuine positive Eguchi–Hanson metric and the full coordinate isometry -/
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

variable [FlatShape]
variable (ha : 0 < a) (h : x ∈ chart a)
include ha h

variable (k : Mark.Band ξ) (g : PeriodFrame.magnitude ξ = a^2)
include k g

omit k in
theorem norm_eq (d : Bool) (v : Space4) :
    metric ξ (spherical d a x) (fderiv ℝ (spherical d a) x v)
      (fderiv ℝ (spherical d a) x v) = Spatial.G a x v v := by
  rw [metric,eval ha h,(affine_match ξ).vector_eq (ALE.from_mem ha h),
    tangent ha h,point_north,Mark.affine_diag,g,Spatial.gram ha h]
  exact ALE.metric_components ha h v

theorem isometry (d : Bool) (u v : Space4) :
    Spatial.G a x u v = metric ξ (spherical d a x)
      (fderiv ℝ (spherical d a) x u) (fderiv ℝ (spherical d a) x v) := by
  have m : Mark.Symm (Spatial.G a x) := (Spatial.regular_EH ha h).sym.self_of_nhds
  have n : Mark.Symm (metric ξ (spherical d a x)) :=
    (metric_regular k _).sym.self_of_nhds
  rw [m.polar,n.polar,← map_add,norm_eq ha h g,norm_eq ha h g,norm_eq ha h g]

omit k in
theorem injective (d : Bool) : Function.Injective (fderiv ℝ (spherical d a) x) := by
  intro y z e
  by_contra r
  have b := (Spatial.regular_EH ha h).pos (y-z) (sub_ne_zero.mpr r)
  change 0 < Spatial.G a x (y-z) (y-z) at b
  rw [←norm_eq ha h g d,map_sub,e,sub_self,map_zero] at b
  exact (lt_irrefl _ b)

end Ricci5.BoltFrame
