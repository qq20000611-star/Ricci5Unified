import Ricci5.KummerRelabelJets

/-! # Linear identification of the full five-dimensional Lichnerowicz operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g r : Jet V} {h s : Jet X} {A : X ≃L[ℝ] V} {b : Sharp V} {d : Sharp X}
  {ι : Type*} [Fintype ι]

variable (p : Carries A g h) (m : g.Metric b) (n : h.Metric d)
include p m n

theorem tensorHess (q : Carries A r s) (t i x y : X) :
    hess (christ d h.d) (dc d h) s t i x y =
      hess (christ b g.d) (dc b g) r (A t) (A i) (A x) (A y) := by
  simp only [hess_apply,gradD_apply,grad_apply,q.second,q.first,q.base,
    differential p m n,connection p m n]

theorem curvature (x y v : X) :
    A (riem h d x y v) = riem g b (A x) (A y) (A v) := by
  simp only [riem,curve_apply,map_add,map_sub,differential p m n,connection p m n]

theorem contraction (a : Frame X ι) (x y : X) :
    ricci a h d x y = ricci (moved A a) g b (A x) (A y) := by
  unfold ricci Frame.tr
  apply Finset.sum_congr rfl
  intro i _
  change _ = a.l i (A.symm (riem _ _ _ _ (A (a.e i))))
  rw [←curvature p m n,A.symm_apply_apply]

theorem transport {κ : Type*} [Fintype κ] (a : Frame X ι) (c : Frame V κ)
    (q : Carries A r s) (x y : X) :
    lich a h d s x y = lich c g b r (A x) (A y) := by
  have l (i : ι) : A (d (a.l i)) = b ((moved A a).l i) := by
    apply inverse p m n
    intro u
    change _ = a.l i (A.symm (A u))
    rw [A.symm_apply_apply]
  have z (x : X) : A (d (s.val x)) = b (r.val (A x)) := inverse p m n (q.base x)
  rw [Green.lich_same c (moved A a)]
  simp only [lich,rough,rmAct,contraction p m n,tensorHess p m n q,q.base,curvature p m n,l,z]
  rfl

end Ricci5.Relabel
