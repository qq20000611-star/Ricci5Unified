import Ricci5.CapStrongDerivative
import Ricci5.EguchiHansonPowerEnvelope

/-! Joint strong continuity, left time derivatives, and both axial
derivatives follow from pointwise properties and dimensional decay. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

namespace PowerField

theorem strong_time (w d : PowerField a T) (ha : 0<a)
    (h : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => w.val r z x) (d.val t z x) (Iic T) t)
    (ht : t≤T) (z : ℝ) :
    HasDerivWithinAt (fun r => w.asLp ha r z) (d.asLp ha t z) (Iic T) t :=
  strong_derivWithin (f:=fun t => w.val t z) (d:=fun t => d.val t z)
    (convex_Iic T) ht (d.major ha) (fun _ m => w.rep ha m z) (d.rep ha ht z)
    (fun _ m => h _ m z) (fun _ m => d.decay _ m z)

theorem strong_axial (w d : PowerField a T) (ha : 0<a)
    (h : ∀ t≤T, ∀ z x, HasDerivAt (fun r => w.val t r x) (d.val t z x) z)
    (ht : t≤T) (z : ℝ) : HasDerivAt (w.asLp ha t) (d.asLp ha t z) z :=
  hasDerivWithinAt_univ.mp <| strong_derivWithin (f:=w.val t) (d:=d.val t)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ z) (d.major ha)
    (fun r _ => w.rep ha ht r) (d.rep ha ht z) (fun r _ x => (h t ht r x).hasDerivWithinAt)
    (fun r _ => d.decay t ht r)

theorem strong_cont (w : PowerField a T) (ha : 0<a)
    (h : ∀ x, ContinuousOn (fun p : ℝ × ℝ => w.val p.1 p.2 x) (Iic T ×ˢ univ)) :
    ContinuousOn (w.asLp ha).uncurry (Iic T ×ˢ univ) := by
  intro p m
  refine strong_dominated (f:=fun r : ℝ × ℝ => w.val r.1 r.2) (w.major ha) ?_
    (w.rep ha m.1 p.2) ?_ (ae_of_all _ fun x => h x p m)
  · filter_upwards [self_mem_nhdsWithin] with r u
    exact w.rep ha u.1 r.2
  · filter_upwards [self_mem_nhdsWithin] with r u
    exact ae_of_all _ (w.decay _ u.1 r.2)

def past (w d : PowerField a T) (ha : 0<a) (t z : ℝ) :=
  extendPast T (fun s => w.asLp ha s z) (fun s => d.asLp ha s z) t

theorem past_eq (w d : PowerField a T) (ha : 0<a) (ht : t≤T) (z : ℝ) :
    w.past d ha t z=w.asLp ha t z := extendPast_eq ht _ _

theorem past_deriv (w d : PowerField a T) (ha : 0<a)
    (h : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => w.val r z x) (d.val t z x) (Iic T) t)
    (ht : t≤T) (z : ℝ) :
    HasDerivAt (fun r => w.past d ha r z) (d.asLp ha t z) t :=
  extendPast_deriv (fun _ m => w.strong_time d ha h m z) ht
end PowerField

end Ricci5.EguchiHanson.Link
