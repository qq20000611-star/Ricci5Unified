import Ricci5.EguchiHansonCylinderDirections

/-! Transfer closedness from the adapted-frame field to the
compactified cylinder pair. Only the equality of the two-form in
the interior is needed. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}

variable {H : Field} {u b : Family} {q : Coeff}

def Realizes (a : ℝ) (H : Field) (q : Coeff) : Prop := ∀ x∈inside,
  quaternionForm a (point a x.1 x.2) (q x)=pulledForm a H (point a x.1 x.2)

def firstAngle : Fin 3 → Fin 4 := ![2,3,1]
def lastAngle : Fin 3 → Fin 4 := ![3,1,2]

theorem Realizes.components (r : Realizes a H q) (h : CompactPair a q u b) (m : x∈inside)
    (i : Fin 3) :
    u x.1 i x.2=speed a x.1*pulledForm a H (point a x.1 x.2) 0 i.succ ∧
    b x.1 i x.2=pulledForm a H (point a x.1 x.2) (firstAngle i) (lastAngle i) := by
  obtain ⟨e,f⟩ := h.components _ m
  rw [r _ m] at e f
  have d := congrFun e i
  have l := congrFun f i
  fin_cases i <;> exact ⟨d,l⟩

theorem regular_point (ha : 0<a) (m : x∈inside) : (radial a x.1,x.2)∈regularBox a :=
  ⟨radial_gt ha m.1,m.2⟩

theorem defect_vanishes (ha : 0<a) (m : x∈inside) (r : Realizes a H q)
    (h : CompactPair a q u b) (k : KernelComponent a H) (i : Fin 3) :
    defect u b i x=0 := by
  let p := point a x.1 x.2
  let F := pulledForm a H
  let J := fun j => matPartial F j p
  have y := regular_point ha m
  have d : FD F p := pulled_diff ha (point_chart ha m) (FD_of_C2 (k.smooth _ y))
  have z : Cyclic J := k.closed ha y
  have l : ∀ᶠ w in 𝓝 p, AngularForms.LeftForm (H w) := k.left _ y
  have da (i j : Fin 3) : angularJet (u x.1 i) x.2 j=speed a x.1*J j.succ 0 i.succ :=
    angular_derivative (a:=a) m (g:=fun t => F t 0 i.succ) (c:=speed a x.1) (d _ _)
      (fun w mw => (r.components h (x:=(x.1,w)) ⟨m.1,mw⟩ i).1) j
  have db : ds b i x=speed a x.1*J 0 (firstAngle i) (lastAngle i) :=
    height_derivative (a:=a) m (g:=fun t => F t (firstAngle i) (lastAngle i))
      (v:=fun s => b s i x.2) (d _ _) (fun s ms => (r.components h (x:=(s,x.2)) ⟨ms,m.2⟩ i).2)
  have sk (p k : Fin 4) : J p k 0= -J p 0 k := partial_skew a l p 0 k
  have e := z 0 (firstAngle i) (lastAngle i)
  rw [sk] at e
  rw [defect,db]
  fin_cases i
  · change speed a x.1*J 0 2 3-(angularJet (u x.1 2) x.2 1-angularJet (u x.1 1) x.2 2)=0
    rw [da,da]
    change J 0 2 3+ -J 2 0 3+J 3 0 2=0 at e
    change speed a x.1*J 0 2 3-(speed a x.1*J 2 0 3-speed a x.1*J 3 0 2)=0
    linear_combination (speed a x.1)*e
  · change speed a x.1*J 0 3 1-(angularJet (u x.1 0) x.2 2-angularJet (u x.1 2) x.2 0)=0
    rw [da,da]
    change J 0 3 1+ -J 3 0 1+J 1 0 3=0 at e
    change speed a x.1*J 0 3 1-(speed a x.1*J 3 0 1-speed a x.1*J 1 0 3)=0
    linear_combination (speed a x.1)*e
  · change speed a x.1*J 0 1 2-(angularJet (u x.1 1) x.2 0-angularJet (u x.1 0) x.2 1)=0
    rw [da,da]
    change J 0 1 2+ -J 1 0 2+J 2 0 1=0 at e
    change speed a x.1*J 0 1 2-(speed a x.1*J 1 0 2-speed a x.1*J 2 0 1)=0
    linear_combination (speed a x.1)*e

end Ricci5.EguchiHanson.Link
