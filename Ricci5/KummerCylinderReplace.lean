import Ricci5.KummerCylinderJetOps

/-! # Replacement on a relative neighborhood, including the slab endpoints -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

theorem JetBound.congr (a : JetBound l T α f z)
    (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) : JetBound l T α g z := by
  have near : ∀ᶠ y in joint l T z,
      (fun t => f y.1 (t,y.2.2)) =ᶠ[𝓝[Icc 0 T] y.2.1] (fun t => g y.1 (t,y.2.2)) := by
    filter_upwards [joint_local (P:=fun i u => f i u = g i u) e] with y d
    have c : ContinuousAt (fun t => (t,y.2.2)) y.2.1 :=
      continuousAt_id.prodMk_nhds continuousAt_const
    have b : Tendsto (fun t => (t,y.2.2)) (𝓝[Icc 0 T] y.2.1) (𝓝[slab T] y.2) :=
      c.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w)
    exact (show f y.1 =ᶠ[𝓝[slab T] y.2] g y.1 from d).comp_tendsto b
  refine ⟨?_,a.lower.congr e,fun i => (a.partials i).congr ?_,a.time.congr ?_⟩
  · filter_upwards [a.smooth,joint_space e,near,e] with y b c d m
    exact ⟨b.space.congr_of_eventuallyEq c.symm,b.time.congr_of_eventuallyEq d.symm m.symm⟩
  · filter_upwards [joint_space e] with v k using dx_congr k i
  filter_upwards [near,e] with y b d using b.derivWithin_eq d

theorem Envelope.congr (a : Envelope l T α f z) (k : Fraction α)
    (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) : Envelope l T α g z :=
  ((a.bound k).congr e).envelope

end Ricci5.Cylinder
