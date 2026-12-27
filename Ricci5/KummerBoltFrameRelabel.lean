import Ricci5.KummerBoltFrameIsometry
import Ricci5.KummerSpatialTransport

/-! # Full second-order change and transport of covariant derivatives on the ring -/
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
def relabel (ha : 0 < a) (h : x ∈ chart a) (g : PeriodFrame.magnitude ξ = a^2)
    (d : Bool) : Change Space4 :=
  change ((spherical_smooth ha h d).of_le (by simp)) (Spatial.equiv _ (injective ha h g d)) rfl

theorem metric_jet (d : Bool) :
    (relabel ha h g d).Pulls (spatial (metric ξ) (spherical d a x))
      (spatial (Spatial.G a) x) := by
  have e : Pullback (spherical d a) (metric ξ) (Spatial.G a) x := by
    filter_upwards [(isOpen_chart _).eventually_mem h] with y m
    exact isometry ha m k g d
  exact e.spatial _ (metric_regular k _).smooth (Spatial.regular_EH ha h).smooth _ rfl

omit k in
theorem field_jet (e : Match H) (f : ∀ d, ContDiff ℝ 2 (H d)) (d : Bool) :
    (relabel ha h g d).Pulls (spatial (expr (H d)) (spherical d a x))
      (spatial (CapTest.transform a (material H)) x) := by
  have t : Pullback (spherical d a) (expr (H d)) (CapTest.transform a (material H)) x := by
    filter_upwards [(isOpen_chart _).eventually_mem h] with y m
    exact pulled ha m e d
  exact t.spatial _ (expr_smooth (f d)).contDiffAt
    (CapTest.smooth ha h (material_smooth (f false) (ALE.from_mem ha h))) _ rfl

theorem gradient (e : Match H) (f : ∀ d, ContDiff ℝ 2 (H d)) (d : Bool) (u v w : Space4) :
    Spatial.nabla a (CapTest.transform a (material H)) x u v w =
      grad (lc (metric ξ) (sharp ξ) (spherical d a x))
        (spatial (expr (H d)) (spherical d a x))
        (fderiv ℝ (spherical d a) x u)
        (fderiv ℝ (spherical d a) x v)
        (fderiv ℝ (spherical d a) x w) :=
  Spatial.pull_grad (metric_jet ha h k g d) (metric_regular k _).metric
    (Spatial.regular_EH ha h).metric (field_jet ha h g e f d) u v w

end Ricci5.BoltFrame
