import Ricci5.KummerOuterActuator
import Ricci5.KummerA2Maximum
import Ricci5.KummerA2AxisChart
import Ricci5.KummerConeMaximum

/-! # Second derivative tests along individual coordinate lines -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

def Curves (P : ℝ → ℝ) (c : ℝ) :=
  ∃ h : ℝ → ℝ, (∀ᶠ s in 𝓝 0, HasDerivAt P (h s) s) ∧ HasDerivAt h c 0

theorem Curves.constant (a : ℝ) : Curves (fun _ => a) 0 :=
  ⟨fun _ => 0,Eventually.of_forall fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem Curves.sub (h : Curves P a) (b : Curves Q c) :
    Curves (fun t => P t - Q t) (a-c) := by
  obtain ⟨f,h,u⟩ := h
  obtain ⟨g,b,v⟩ := b
  exact ⟨_,(h.and b).mono (fun _ d => d.1.sub d.2),u.sub v⟩

theorem Curves.mul (h : Curves P a) (k : ℝ) : Curves (fun t => k * P t) (k*a) := by
  obtain ⟨f,h,u⟩ := h
  exact ⟨_,h.mono (fun _ d => d.const_mul k),u.const_mul k⟩

theorem Curves.addConst (h : Curves P a) (k : ℝ) : Curves (fun t => P t + k) a := by
  obtain ⟨f,h,u⟩ := h
  exact ⟨f,h.mono (fun _ d => d.add_const k),u⟩

theorem Curves.congr (h : Curves P a) (d : P =ᶠ[𝓝 0] Q) : Curves Q a := by
  obtain ⟨f,h,u⟩ := h
  exact ⟨f,((eventually_eventually_nhds.mpr d).and h).mono
    (fun _ v => v.2.congr_of_eventuallyEq (Filter.EventuallyEq.symm v.1)),u⟩

theorem Curves.nonpos (h : Curves P a) (k : IsLocalMax P 0) : a ≤ 0 := by
  obtain ⟨f,h,u⟩ := h
  have b := Kummer.FlatCone.line_second_nonpos k h.self_of_nhds.continuousAt
  have j : deriv P =ᶠ[𝓝 0] f := h.mono fun _ l => l.deriv
  rwa [j.deriv_eq,u.deriv] at b

end Ricci5.Outer
