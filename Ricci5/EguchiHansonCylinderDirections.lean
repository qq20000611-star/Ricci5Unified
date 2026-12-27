import Ricci5.EguchiHansonClosedComponent
import Ricci5.EguchiHansonSymbolEstimate

/-! Differentiate entries of a two-form in the compactified cylinder.
Only their agreement on the open cylinder is used. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}

variable {g : Space4 → ℝ} {c : ℝ} {f : Angle → ℝ}
def angularJet (f : Angle → ℝ) (z : Angle) : Vec := ![dx f z,dy f z,dz f z]

theorem angular_derivative (m : x∈inside)
    (d : DifferentiableAt ℝ g (point a x.1 x.2))
    (e : ∀ z∈OpenAngles, f z=c*g (point a x.1 z)) (i : Fin 3) :
    angularJet f x.2 i=c*partialDeriv g i.succ (point a x.1 x.2) := by
  have h (p) := (line_deriv d p).const_mul c
  let w := point a x.1 x.2
  fin_cases i
  · have r : vary w 1=fun t => point a x.1 (t,x.2.2) := by funext t k; fin_cases k <;> rfl
    have u := h 1
    change vary (point a x.1 x.2) 1=_ at r
    rw [r] at u
    exact (u.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds m.2.1] with t ht
      exact e _ ⟨ht,m.2.2⟩)).deriv
  · have r : vary (point a x.1 x.2) 2=fun t => point a x.1 (x.2.1,t,x.2.2.2) := by
      funext t k; fin_cases k <;> rfl
    have u := h 2
    rw [r] at u
    exact (u.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds m.2.2.1] with t ht
      exact e _ ⟨m.2.1,ht,m.2.2.2⟩)).deriv
  · have r : vary (point a x.1 x.2) 3=fun t => point a x.1 (x.2.1,x.2.2.1,t) := by
      funext t k; fin_cases k <;> rfl
    have u := h 3
    rw [r] at u
    exact (u.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds m.2.2.2] with t ht
      exact e _ ⟨m.2.1,m.2.2.1,ht⟩)).deriv

theorem height_derivative (m : x∈inside) {v : ℝ → ℝ}
    (d : DifferentiableAt ℝ g (point a x.1 x.2))
    (e : ∀ s∈Ioo (0:ℝ) 1, v s=g (point a s x.2)) :
    deriv v x.1=speed a x.1*partialDeriv g 0 (point a x.1 x.2) := by
  have r : vary (point a x.1 x.2) 0=fun t => coords (t,x.2) := by
    funext t k; fin_cases k <;> rfl
  have u := line_deriv d 0
  rw [r] at u
  have t : HasDerivAt (fun z => g (coords (z,x.2)))
      (partialDeriv g 0 (point a x.1 x.2)) (radial a x.1) := u
  rw [mul_comm]
  exact ((t.comp x.1 (radial_deriv a m.1)).congr_of_eventuallyEq
    (show v=ᶠ[𝓝 x.1] _ by filter_upwards [isOpen_Ioo.mem_nhds m.1] with s hs; exact e s hs)).deriv

end Ricci5.EguchiHanson.Link
