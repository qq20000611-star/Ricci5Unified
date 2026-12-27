import Ricci5.KummerALEOriented

/-! # The lifted period and its first two spatial derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer.PeriodFrame
open scoped Quaternion
variable {q p : ℍ} {Q : ℝ → ℍ} {A : ℝ → Spin} {U : ℝ → Spin} {B f : ℝ → ℝ}

def regular (v : Spin) := 0 < Kummer.PeriodFrame.horizontal v
def area (A : ℝ → Spin) := magnitude ∘ A
def attitude (A : ℝ → Spin) := lift ∘ A
def spin (A : ℝ → Spin) := angular (attitude A)
def tangent (A : ℝ → Spin) := direction (area A) (deriv (area A)) (spin A)

theorem regular.positive (h : regular v) : 0 < magnitude v :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _))

theorem regular.area (h : regular v) : ContDiffAt ℝ ∞ magnitude v := by
  have l : ContDiffAt ℝ ∞ Kummer.PeriodFrame.horizontal v :=
    (((contDiff_apply ℝ ℝ 0).contDiffAt.pow 2).add
      ((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2)).sqrt (Real.sqrt_pos.mp h).ne'
  exact ((l.pow 2).add ((contDiff_apply ℝ ℝ 2).contDiffAt.pow 2)).sqrt
    (Real.sqrt_pos.mp h.positive).ne'

theorem regular.eventually (h : regular (A t)) (d : DifferentiableAt ℝ A t) :
    ∀ᶠ s in 𝓝 t, regular (A s) := by
  have k : Continuous Kummer.PeriodFrame.horizontal := by unfold Kummer.PeriodFrame.horizontal; fun_prop
  exact (k.continuousAt.comp d.continuousAt).eventually (lt_mem_nhds h)

theorem area_rate (h : regular (A t)) (d : DifferentiableAt ℝ A t) :
    HasDerivAt (area A) (deriv (area A) t) t :=
  ((h.area.differentiableAt (by simp)).comp t d).hasDerivAt

theorem phase_first (h : regular (A t)) (d : DifferentiableAt ℝ A t) :
    world (attitude A t) (tangent A t) = deriv A t := by
  have g := h.eventually d
  have y := curve_first (area_rate h d)
    (((lift_smoothAt h).differentiableAt (by simp)).comp t d)
    (g.mono fun _ l => lift_unit l)
  exact (y.congr_of_eventuallyEq (g.mono fun _ l => (oriented l).symm) (f₁:=A)).deriv.symm

theorem spin_smooth (h : ∀ z, regular (A z)) (d : ContDiff ℝ 2 A) :
    Differentiable ℝ (spin A) := by
  have e : ContDiff ℝ 2 (attitude A) := contDiff_iff_contDiffAt.mpr fun z =>
    ((lift_smoothAt (h z)).of_le (by simp)).comp z d.contDiffAt
  have k := e.differentiable (by norm_num)
  have l := e.differentiable_deriv_two
  exact (axes.differentiable.comp ((conjugate.differentiable.comp k).mul l)).const_smul (2:ℝ)

theorem tangent_rate (h : ∀ z, regular (A z)) (d : ContDiff ℝ 2 A) (t : ℝ) :
    SpinRate (tangent A) (deriv (tangent A) t) t := by
  have e : ContDiff ℝ 2 (area A) := contDiff_iff_contDiffAt.mpr fun z =>
    ((h z).area.of_le (by simp)).comp z d.contDiffAt
  have k := e.differentiable (by norm_num)
  have l := e.differentiable_deriv_two
  have y := differentiable_pi.mp (spin_smooth h d)
  apply hasDerivAt_pi.mp
  apply DifferentiableAt.hasDerivAt
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [tangent,direction,velocity]
  · exact (k.mul (y 1)) t
  · exact (k.mul (y 0)) t
  · exact l t

theorem phase_second (h : ∀ z, regular (A z)) (d : ContDiff ℝ 2 A) (t : ℝ) :
    world (attitude A t) (deriv (tangent A) t - crossProduct3 (spin A t) (tangent A t)) =
      deriv (deriv A) t := by
  have y : Differentiable ℝ (attitude A) := fun z =>
    ((lift_smoothAt (h z)).differentiableAt (by simp)).comp z (d.differentiable (by norm_num) z)
  have k := curve_second
    (Eventually.of_forall fun z => area_rate (h z) (d.differentiable (by norm_num) z))
    (Eventually.of_forall y) (Eventually.of_forall fun z => lift_unit (h z)) (tangent_rate h d t)
  have a : curve (area A) (attitude A) = A := funext fun z => oriented (h z)
  rw [a] at k
  exact k.deriv.symm

end Ricci5.ALE
