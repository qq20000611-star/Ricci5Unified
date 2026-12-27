import Ricci5.KummerA1GeodesicJet

/-! # The mixed second jet and the torsion-free cancellation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem covariant_symm [OpenD D']
    (g : Sym D' G) (h : smoothMap D φ) (e : z ∈ D) (w : lift φ z ∈ D') (i j k : Ix) :
    covariant G φ i z k j = covariant G φ j z k i := by
  rw [covariant_apply,covariant_apply]
  apply congrArg₂ (· + ·)
  · exact (h.part k).swap _ _ e
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => ?_))
  rw [g.torsion k m l w]
  ring

theorem Seed.cov_0n (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L)
    (i : N) (b : Ix) :
    covariant G φ 0 (axis z) b i.succ = X 0 (jac φ b i.succ) (axis z) +
      ∑ j : N, X 0 Z z * (gamma G b 0 j.succ (lift (axMap Z) z) * A j i z) := by
  rw [covariant_apply,h.jet.toFirstJet.lift_eq e]
  simp only [Fin.sum_univ_succ (n:=4),h.j0n e,h.jn0 e,h.jnn e,h.j00 e,
    zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero]

theorem Seed.cov_parallel (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L)
    (b : Ix) (i : N) : covariant G φ 0 (axis z) b i.succ = 0 := by
  rw [h.cov_0n e i b]
  cases b using Fin.cases with
  | zero =>
    have q (j : N) := h.axes.ambient.zt j.succ_ne_zero (h.axes.arc.maps e)
    simp only [fixed_point] at q
    have v : X 0 (jac φ 0 i.succ) (axis z) = 0 :=
      h.jet.toFirstJet.pd_cross h.jet.map (Or.inl rfl) e i
    simp [v,q]
  | succ l =>
    have f : X 0 (jac φ l.succ i.succ) (axis z) = X 0 (A l i) z :=
      h.jet.toFirstJet.pd_block h.jet.map (Or.inl rfl) e l i
    have v : X 0 (A l i) z = ∑ j, generator G Z l j z * A j i z :=
      congrArg (fun B => B l i) (h.axes.parallel e)
    rw [f,v,←Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [generator_eq]; ring

theorem Seed.cov_zero (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L)
    (i : N) : covariant G φ i.succ (axis z) = 0 := by
  apply Matrix.ext
  intro b l
  cases l using Fin.cases with
  | succ j => exact h.geodesic e b i j
  | zero =>
    have v : lift φ (axis z) ∈ cyl S T R := by
      rw [h.jet.toFirstJet.lift_eq e]; exact h.axes.arc.maps e
    exact (covariant_symm h.axes.ambient.sym h.jet.map (axis_in e) v _ _ _).trans
      (h.cov_parallel e b i)

end Ricci5.Kummer.AxisChart
