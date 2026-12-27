import Ricci5.KummerA5AffineReadings

/-! # Genuine space and one-sided time derivatives in the scaled chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

structure BoxDeriv (κ : ℝ) (U : Jet) : Prop where
  first : ∀ t ∈ Icc (-(κ^2)) 0, ∀ x, HasDerivAt (fun y => U .v (t,y)) (U .z (t,x)) x
  second : ∀ t ∈ Icc (-(κ^2)) 0, ∀ x, HasDerivAt (fun y => U .z (t,y)) (U .zz (t,x)) x
  time : ∀ x, ∀ t ∈ Icc (-(κ^2)) 0, HasDerivWithinAt (fun s => U .v (s,x)) (U .t (t,x))
    (Icc (-(κ^2)) 0) t

variable {p : Params} {u : Point} {κ r c : ℝ} {U : Jet}

theorem Classical.rescale (a : Classical p U) (g : 0 < κ)
    (h : MapsTo (boxMap u r) (Qbox κ) p.strip) :
    BoxDeriv κ (rescaled u r U) := by
  have y : MapsTo (fun t => u.1+r^2*t) (Icc (-(κ^2)) 0) p.I :=
    fun t i => h (show (t,0) ∈ Qbox κ from ⟨by simpa,i⟩)
  constructor
  · intro t i x
    have v := (a.space _ (y i) (u.2+r*x)).comp x (((hasDerivAt_id' x).const_mul r).const_add u.2)
    simpa [rescaled,deg,scaled,boxMap,Function.comp_def,mul_comm] using! v
  · intro t i x
    have v := ((a.second _ (y i) (u.2+r*x)).comp x
      (((hasDerivAt_id' x).const_mul r).const_add u.2)).const_mul r
    simpa [rescaled,deg,scaled,boxMap,Function.comp_def,sq,mul_comm,mul_left_comm,mul_assoc] using! v
  intro x t i
  have v := (a.time (u.2+r*x) _ (y i)).comp t
    (((hasDerivAt_id' t).const_mul (r^2)).const_add u.1).hasDerivWithinAt y
  simpa [rescaled,deg,scaled,boxMap,Function.comp_def,mul_comm] using! v

theorem Classical.window (a : Classical p U) (i : Centre p c u) (f : Fits p) :
    BoxDeriv p.κ (rescaled u (p.ρ c u) U) := by
  apply a.rescale p.aperture.1
  intro y h
  have e := mem_image_of_mem (boxMap u (p.ρ c u)) h
  rw [window_image i f] at e
  exact e.1

end Ricci5.Kummer.Terminal
