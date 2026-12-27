import Ricci5.KummerA5Descent

/-! # Propagation from the last two derivatives to all the low modes on an entire box -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c ε : ℝ} {j : ℕ}

theorem Coarse.step (l : j ≤ p.k) (h : Coarse p c ε (j+1)) (g : Coarse p c ε (j+2)) :
    Coarse p c ε j := by
  obtain ⟨A,x,a⟩ := h
  obtain ⟨B,y,b⟩ := g
  let D := expense p c ε
  let L := D * geom (exponent p j)
  have v : 0 < D := expense_pos p c ε
  have w : 0 < L := mul_pos v (geom_pos (exponent_low l))
  have t := p.speed
  refine ⟨L+A+(p.a*B+D),by positivity,?_⟩
  intro f V M m n
  have i := a m n
  rw [exponent_next] at i
  have z := m.drift_bound (j:=j) (by omega) (b m n)
  rw [show exponent p (j+2) = exponent p j - 2 by unfold exponent; push_cast; ring] at z
  have r := m.input.nn
  rw [add_mul _ _ M,add_mul L A M]
  exact descend_step (level_pos p n) (by positivity : 0 ≤ A*M)
    (by positivity : 0 ≤ (p.a*B+D)*M) (exponent p j) (m.dx _ _) (m.dt _ _)
    (m.remainder l n) i z

theorem coarse_all (p : Params) (c ε : ℝ) (j : ℕ) (q : j ≤ p.k+2) : Coarse p c ε j := by
  by_cases h : j ≤ p.k
  · exact Coarse.step h (coarse_all p c ε (j+1) (by omega))
      (coarse_all p c ε (j+2) (by omega))
  exact coarse_high c ε (lt_of_not_ge h) q
termination_by p.k+2-j

theorem coarse_small (p : Params) (c ε : ℝ) (j : ℕ) (l : j ≤ p.k) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f V M⦄, Matched p c ε f V M →
      ∀ ⦃r⦄, 0 < r → ∀ ⦃n⦄, r ≤ level p n → level p n ≤ 2*r →
        Bdd (patch p c r) (old p f V n j) (C * M * r ^ exponent p j) := by
  obtain ⟨A,x,e⟩ := coarse_all p c ε j (by omega)
  refine ⟨A * 2^exponent p j,by positivity,?_⟩
  intro f V M m r d n k b
  apply ((e m n).restrict (show patch p c r ⊆ patch p c (level p n)
    from fun _ u => u.inc k)).mono
  have a := Real.rpow_le_rpow (level_pos p n).le b (exponent_low l).le
  rw [Real.mul_rpow (by norm_num) d.le] at a
  exact (mul_le_mul_of_nonneg_left a (mul_nonneg x.le m.input.nn)).trans_eq (by ring)

end Ricci5.Kummer.Terminal
