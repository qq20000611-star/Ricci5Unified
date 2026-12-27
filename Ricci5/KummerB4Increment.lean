import Ricci5.KummerB4Perturb

/-! # A uniform estimate for inserting a correction at one background -/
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
def increment (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
    (v : ChangeField X) (r : Sharp (Space X)) :=
  action a x y p v + second a x y p v.1 r

theorem increment_bound (j : Accept P v r d) (h : H d w v) {C : ℝ} (k : ∀ i, w i ≤ C) :
    H d w (fun i => increment a x y (P i) (v i) (r i)) := by
  have l := (linear_degree a x y).bound j.base h
  rw [pow_one] at l
  have q := (quad_degree a x y).bound (param_bound (h.bounded k) j) h.fst
  exact l.add (q.weaken (max 1 C) (le_max_left _ _) fun i => by
    rw [Pi.pow_apply,sq]
    exact mul_le_mul_of_nonneg_right ((k i).trans (le_max_right _ _)) (h.nonneg i))

theorem value_split (j : Accept P v r d) (i : Points I) (t : Form (Space X)) :
    value a x y (P i) t (v i) (r i) =
      baseline a x y (P i) t + increment a x y (P i) (v i) (r i) := by
  rw [j.formula a x y,increment,add_assoc]

end Base

end Ricci5.Kummer.Residual
