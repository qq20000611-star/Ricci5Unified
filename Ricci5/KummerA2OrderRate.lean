import Ricci5.KummerA2Costs

/-! # Hölder and uniform estimates from the rate at a word and its immediate derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def fullCost (B : ℝ) (k : ℕ) (a : ℝ) :=
  sumCost B k a + parCost a + timeCost (1+a)

variable {B a C : ℝ} {u : Family} {k : ℕ} {w : Word}

theorem sumCost_pos (B k a) : 0 < sumCost B k a := upto_pos _ _

namespace Fraction
variable (p : Fraction a)
include p

theorem costSup (B k) : sumCost B k a ≤ fullCost B k a := by
  unfold fullCost; linarith [p.par,p.tick]
theorem costPar (B k) : parCost a ≤ fullCost B k a := by
  unfold fullCost; linarith [sumCost_pos B k a,p.tick]
theorem costTick (B k) : timeCost (1+a) ≤ fullCost B k a :=
  le_add_of_nonneg_left (add_pos (sumCost_pos _ _ _) p.par).le
theorem cost (B k) : 0 < fullCost B k a :=
  p.par.trans_le (p.costPar B k)

theorem bound (d : 0 < B) (c : 0 ≤ C) (j : degree w ≤ k)
    (h : Rate u w (orders k a w) C) :
    Bdd univ (total B u w) (fullCost B k a * C) := by
  intro z _
  apply (h.bound d (p.order j) c z).trans
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_right
    ((upto_le (fun v => geom (orders k a v) * B^(orders k a v)) j).trans (p.costSup B k)) c

theorem osc (d : 0 < B) (c : 0 ≤ C) (v : Coherent u) (j : degree w = k)
    (h : Rate u w (orders k a w) C)
    (l : ∀ i, Rate u (i::w) (orders k a (i::w)) C) :
    Osc univ (total B u w) a (fullCost B k a * C) := by
  rw [order_eq j] at h
  have x (i) := l (some i)
  have y := l none
  simp only [order_space,order_time,order_eq j] at x y
  apply Osc.mono _ (mul_le_mul_of_nonneg_right (p.costPar B k) c)
  exact fun _ _ _ _ _ r g => sum_pair d p.pos p.lt c v (h.sum d p.pos) (h.onSet univ)
    (fun i => (x i).onSet _) (y.onSet _) (fun _ _ => trivial) g r

theorem clock (d : 0 < B) (c : 0 ≤ C) (v : Coherent u) (j : degree w + 1 = k)
    (h : Rate u w (orders k a w) C) (l : Rate u (none::w) (orders k a (none::w)) C) :
    Tick univ (total B u w) (1+a) (fullCost B k a * C) := by
  rw [order_pre j] at h
  rw [order_time,order_pre j] at l
  apply Tick.mono _ (mul_le_mul_of_nonneg_right (p.costTick B k) c)
  exact fun _ _ _ _ _ r g t => sum_time d p.next p.two c v (h.sum d p.next)
    (h.onSet univ) (l.onSet _) trivial g r t
end Fraction

end Ricci5.Kummer.AxisHeat
