import Ricci5.EguchiHansonCylinderClosure

/-! Lichnerowicz kernel components close the compactified cylinder
pair, including the all-angular component of the differential. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}

variable {H : Field} {u b : Family} {q : Coeff}

theorem tangential_vanishes (ha : 0<a) (m : x∈inside) (r : Realizes a H q)
    (h : CompactPair a q u b) (k : KernelComponent a H) :
    tangentialD b x=0 := by
  let p := point a x.1 x.2
  let F := pulledForm a H
  let J := fun j => matPartial F j p
  have y := regular_point ha m
  have d : FD F p := pulled_diff ha (point_chart ha m) (FD_of_C2 (k.smooth _ y))
  have z : Cyclic J := k.closed ha y
  have db (i : Fin 3) : angularJet (b x.1 i) x.2 i=J i.succ (firstAngle i) (lastAngle i) := by
    rw [angular_derivative (a:=a) m (g:=fun t => F t (firstAngle i) (lastAngle i)) (c:=1) (d _ _)
      (fun w mw => ((r.components h (x:=(x.1,w)) ⟨m.1,mw⟩ i).2).trans (one_mul _).symm)]
    rw [one_mul]
    rfl
  change angularJet (b x.1 0) x.2 0+angularJet (b x.1 1) x.2 1+angularJet (b x.1 2) x.2 2=0
  rw [db,db,db]
  exact z 1 2 3

theorem static_hodge (ha : 0<a) (r : Realizes a H q)
    (h : CompactPair a q u b) (k : KernelComponent a H) :
    ∀ᵐ y ∂metricEndVolume a a, hodgeD a u b y=0 := by
  filter_upwards [ae_box ha] with y hy
  have m := pull_inside ha hy
  simp only [hodgeD,tangential_vanishes ha m r h k,defect_vanishes ha m r h k,
    zero_div,neg_zero,mul_zero,add_zero]
  rfl

theorem Realizes.regular (r : Realizes a H q) (ha : 0<a)
    (h : CompactPair a q u b) (k : KernelComponent a H) : RegularPair a q u b :=
  ⟨h.jets.toCylinder ha (static_hodge ha r h k),h.traces,h.imag,h.components⟩

end Ricci5.EguchiHanson.Link
