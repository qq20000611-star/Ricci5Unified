import Ricci5.KummerA1MetricScales

/-! # A scalar identity isolating the quadratic axial gauge correction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


theorem Seed.correction_flat (h : Seed S T R L a G Z A φ) :
    Flat (cyl S T L) (part φ 0-Z) := by
  have v : Vanish (cyl S T L) (part φ 0-Z) := fun z e => sub_eq_zero.mpr
    ((h.jet.toFirstJet.base e).trans (h.axes.arc.axial e))
  refine ⟨v,fun i => ?_⟩
  by_cases l : i = 0
  · subst i
    exact v.tangent h.jet.correction.reg.smooth (Or.inl rfl)
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    intro z e
    have t := (h.jet.regular 0).smooth.psub h.axes.arc.smooth (some i.succ) (axis_in e)
    exact t.trans (sub_eq_zero.mpr ((h.j0n e i).trans
      (h.axes.arc.axial.normal h.axes.arc.smooth l (axis_in e)).symm))

def transport (F : Scalar) (W : VF Ix) :=
  Dt F - fun z => ∑ i, X i F z * W i z

theorem Seed.gauge_remainder (h : Seed S T R L a G Z A φ)
    (v : Velocity (cyl S T L) φ W) :
    EqOn (W 0 - w₀ Z) (transport (part φ 0-Z) W * (X 0 Z)⁻¹) (cyl S T L) := by
  intro z e
  have n : X 0 Z z ≠ 0 := (h.axes.posX.pos e).ne'
  have s (i : Ix) : X i (part φ 0-Z) z = jac φ 0 i z - X i Z z :=
    (h.jet.regular 0).smooth.psub h.axes.arc.smooth _ e
  have t : Dt (part φ 0-Z) z = Dt (part φ 0) z - Dt Z z :=
    (h.jet.regular 0).smooth.psub h.axes.arc.smooth _ e
  have b (i : N) : X i.succ Z z = 0 :=
    h.axes.arc.axial.normal h.axes.arc.smooth (Fin.succ_ne_zero _) e
  simp only [Pi.sub_apply,w₀,Pi.div_apply,Pi.mul_apply,transport,Pi.inv_apply,t,
    ←v z e 0, Fin.sum_univ_succ (n:=4), s, b, sub_zero]
  field_simp
  ring

end Ricci5.Kummer.AxisChart
