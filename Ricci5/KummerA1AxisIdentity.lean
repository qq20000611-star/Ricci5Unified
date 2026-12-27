import Ricci5.KummerA1Pullback

/-! # The pullback metric is the identity at every axial point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem Seed.axis_metric (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    mat (pulled G φ) (axis z) = 1 := by
  apply Matrix.ext
  intro i j
  rw [mat_apply,pulled_eq,h.jet.toFirstJet.lift_eq e,form_eq]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp only [Fin.sum_univ_succ (n:=4),h.j00 e,h.jn0 e,mat_apply,zero_mul,mul_zero,
      Finset.sum_const_zero,add_zero,h.length e]
    simp
  · simp [Fin.sum_univ_succ (n:=4),h.jn0 e,h.j0n e,h.cross_z e,Matrix.one_apply]
    exact Ne.symm (Fin.succ_ne_zero _)
  · simp [Fin.sum_univ_succ (n:=4),h.jn0 e,h.j0n e,h.cross_n e]
  rename_i i j
  simp only [Fin.sum_univ_succ (n:=4),h.j0n e,h.jnn e,zero_mul,mul_zero,Finset.sum_const_zero,
    zero_add,mat_apply]
  have b := congrArg (fun B => B i j) (h.axes.orth z e)
  rw [form_columns,form_eq] at b
  simpa only [Matrix.one_apply,Fin.succ_inj,mat_apply,normalMetric,normalBlock,atZ,
    Function.comp_apply] using b

theorem Seed.normalized (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    (mat (jac φ) (axis z))ᵀ * mat G (lift (axMap Z) z) * mat (jac φ) (axis z) = 1 := by
  have q := h.axis_metric e
  rwa [mat_pulled,h.jet.toFirstJet.lift_eq e] at q

theorem Seed.center_metric (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    mat (pulled G φ) (center z) = 1 := by
  have q := h.axis_metric (center_in e)
  rwa [center,pin_axis] at q

end Ricci5.Kummer.AxisChart
