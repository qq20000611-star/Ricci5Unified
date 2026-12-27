import Ricci5.KummerA1MetricDerivative

/-! # All five components of the geodesic normal second jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem Adapted.odd_hess (h : Adapted (cyl S T L) a G Z A φ) (e : z ∈ cyl S T L)
    (l i j : N) : X i.succ (jac φ l.succ j.succ) (axis z) = 0 := by
  have f := (h.regular l.succ).smooth
  have v := ((h.equivariant l.succ).dx f j.succ).dx (f.partial _) i.succ
  simp only [sign_succ,neg_mul,one_mul,neg_neg] at v
  exact v.zero e

theorem Seed.cov_nn (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) (i j : N) (b : Ix) :
    covariant G φ i.succ (axis z) b j.succ =
      X i.succ (jac φ b j.succ) (axis z) +
      ∑ l : N, ∑ m : N, A l i z *
        (gamma G b l.succ m.succ (lift (axMap Z) z) * A m j z) := by
  rw [covariant_apply,h.jet.toFirstJet.lift_eq e]
  simp only [Fin.sum_univ_succ (n:=4),h.j0n e,h.jnn e,zero_mul,mul_zero,Finset.sum_const_zero,
    zero_add]

theorem Seed.geodesic (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L)
    (b : Ix) (i j : N) : covariant G φ i.succ (axis z) b j.succ = 0 := by
  rw [h.cov_nn e i j]
  cases b using Fin.cases with
  | zero =>
    rw [jac,h.jet.geodesic z e i j,secondNormal_eq,form_eq]
    apply neg_add_cancel
  | succ l =>
    have u (r s : N) := h.axes.ambient.normal l.succ_ne_zero r.succ_ne_zero s.succ_ne_zero
      (h.axes.arc.maps e)
    simp only [fixed_point] at u
    simp [h.jet.odd_hess e,u]

end Ricci5.Kummer.AxisChart
