import Ricci5.KummerB4Perturb

/-! # Lossless comparison for the same correction in two frames -/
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
theorem action_diff (p : Nearby d u P Q) (h : H d w v) :
    H d (w*u) (fun i => action a x y (P i) (v i) - action a x y (Q i) (v i)) := by
  have l := (linear_degree a x y).coefficients p h
  rwa [pow_one] at l

theorem same_field (p : Nearby d u P Q) (j : Accept P v r d) (l : Accept Q v s d)
    (h : H d w v) {C : ℝ} (k : ∀ i, w i ≤ C) :
    H d (w*u) (fun i =>
      (action a x y (P i) (v i) + second a x y (P i) (v i).1 (r i)) -
      (action a x y (Q i) (v i) + second a x y (Q i) (v i).1 (s i))) := by
  have c := param_close p (Nearby.refl (h.bounded k) p.dist.nonneg) j l
  have q := (quad_degree a x y).coefficients c h.fst
  have e (i) : (w^2*u) i ≤ max 1 C * (w*u) i := by
    simp only [Pi.mul_apply,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right ((k i).trans (le_max_right _ _))
      (mul_nonneg (h.nonneg i) (p.dist.nonneg i))
  exact ((action_diff a x y p h).add (q.weaken _ (le_max_left _ _) e)).congr
    (fun i => (add_sub_add_comm _ _ _ _).symm)

end Base

end Ricci5.Kummer.Residual
