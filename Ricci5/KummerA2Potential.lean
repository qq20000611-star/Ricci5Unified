import Ricci5.KummerA2Rough

/-! # Absolute convergence and spatial differentiability of the zero-initial potential -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def potential (B : ℝ) (F : Field) := total B (heatPart F)

@[simp] theorem degree_second (i) : degree (second i) = 2 := rfl
@[simp] theorem degree_dt : degree dt = 2 := rfl
theorem second_space (i) : HasSpace (second i) := HasSpace.head i _

def basicCost (B a : ℝ) := (geom 2 * B^(2:ℝ) + fullCost B 2 a)*kernelCost

variable {B a M T : ℝ} {F : Field} {w : Word}

theorem basicCost_pos (d : 0 < B) (p : Fraction a) : 0 < basicCost B a :=
  mul_pos (add_pos (mul_pos (geom_pos (by norm_num)) (by positivity)) (p.cost _ _))
    kernelCost_pos

namespace Rough
variable (f : Rough T a M F) (d : 0 < B)
include f d

theorem lowSum (l : degree w ≤ 1) : Converges B (heatPart F) w := by
  apply (plain_rate f.nn f.bound (w:=w) (by omega)).sum d
  linarith [show (degree w : ℝ) ≤ 1 by exact_mod_cast l]

theorem spaceSum (s : HasSpace w) (l : degree w ≤ 2) : Converges B (heatPart F) w :=
  (f.rate s (by omega)).sum d (f.frac.order l)

theorem along (l : degree w ≤ 1) (i : Ix) :
    Along (some i) (potential B F w) (potential B F (some i::w)) := by
  have e : degree (some i::w) ≤ 2 := by simp [cost]; omega
  exact series_along d (heat_coherent f.data) (f.lowSum d l)
    (f.rate (.head _ _) (e.trans (by decide))) (f.frac.order e)

theorem at_zero (w : Word) {z : Y} (j : z.1 ≤ 0) : potential B F w z = 0 :=
  total_past d f.past w j

theorem empty_bound : Bdd univ (potential B F []) (basicCost B a*M) := by
  intro z _
  have l := (plain_rate f.nn f.bound (w:=[]) (by decide)).bound d (by norm_num)
    (mul_nonneg kernelCost_pos.le f.nn) z
  simp only [degree_nil,Nat.cast_zero,sub_zero] at l
  apply l.trans
  unfold basicCost
  have j := f.frac.cost B 2
  have c := kernelCost_pos
  have m := f.nn
  nlinarith [show 0 ≤ fullCost B 2 a * kernelCost * M by positivity]

theorem space_bound (s : HasSpace w) (l : degree w ≤ 2) :
    Bdd univ (potential B F w) (basicCost B a*M) := by
  apply (f.frac.bound d (mul_nonneg kernelCost_pos.le f.nn) l
    (f.rate s (by omega))).mono
  rw [basicCost,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg (geom_pos (by norm_num)).le (by positivity)))
    (mul_nonneg kernelCost_pos.le f.nn)
end Rough

end Ricci5.Kummer.AxisHeat
