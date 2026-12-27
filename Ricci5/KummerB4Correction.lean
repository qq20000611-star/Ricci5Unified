import Ricci5.KummerB4Increment

/-! # Nonlinear cost of one further correction in the same shifted frame -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

namespace Base
variable (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
variable {P Q : Points I → Base X} {v z : Points I → ChangeField X}
    {r s : Points I → Sharp (Space X)} {t t' : Points I → Form (Space X)}
theorem second_diff (j : Accept P v r d) (l : Accept P z s d)
    (h : H d w v) (k : H d w z) (e : H d u (fun i => v i - z i))
    {C : ℝ} (b : ∀ i, w i ≤ C) :
    H d (w*u) (fun i => second a x y (P i) (v i).1 (r i) -
      second a x y (P i) (z i).1 (s i)) := by
  have c := param_close (Nearby.refl j.base e.nonneg) ⟨h.bounded b,k.bounded b,e⟩ j l
  have e' : H d u (fun i => (v i).1 - (z i).1) := by
    simpa only [Prod.fst_sub] using e.fst
  have q := (quad_degree a x y).quadratic c h.fst k.fst e' b
  simpa only [quadTerm_eval] using q

theorem insert_w (j : Accept P (fun i => v i+z i) r d) (l : Accept P v s d)
    {t : Points I → Form (Space X)} (h : H d w v) (k : H d u z)
    {C : ℝ} (b : ∀ i, (w+u) i ≤ C) :
    H d ((w+u)*u) (fun i =>
      value a x y (P i) (t i) (v i+z i) (r i) - value a x y (P i) (t i) (v i) (s i) -
        action a x y (P i) (z i)) := by
  have q := second_diff a x y j l (h.add' k)
    (h.mono fun i => le_add_of_nonneg_right (k.nonneg i))
    (k.congr fun i => (add_sub_cancel_left (v i) (z i)).symm) b
  refine q.congr fun i => ?_
  rw [j.formula a x y,l.formula a x y,action_add]
  abel

end Base

end Ricci5.Kummer.Residual
