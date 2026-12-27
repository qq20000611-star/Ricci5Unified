import Ricci5.KummerBarrierMaximum
import Ricci5.KummerBarrierBill

/-! # Compensating a positive scalar source by one nonnegative potential -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

variable {X : Type*} [TopologicalSpace X] {T t C D A B K : ℝ} {f g r : ℝ → X → ℝ}

variable [CompactSpace X]

theorem Rate.uniform (h : Rate T f C) (p : 0 < T) :
    ∃ B, ∀ t ∈ Ico 0 T, ∀ x, f t x ≤ B := by
  obtain ⟨B,b⟩ := (isCompact_range (h.continuous.slice ⟨le_rfl,p⟩)).bddAbove
  refine ⟨B+(|C|+1)*T,?_⟩
  intro t i x
  exact (h.max_bound (fun y => b (mem_range_self y)) i x).trans
    (add_le_add le_rfl (mul_le_mul (add_le_add (le_abs_self _) le_rfl) i.2.le i.1
      (by positivity)))

theorem absolute (p : 0 < T) (u : Rate T (fun t x => f t x + 64*C^2*g t x) D)
    (l : Rate T (fun t x => -f t x) 0) (n : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ g t x) :
    ∃ B, ∀ t ∈ Ico 0 T, ∀ x, |f t x| ≤ B := by
  obtain ⟨U,e⟩ := u.uniform p
  obtain ⟨L,b⟩ := l.uniform p
  refine ⟨max L U,fun t i x => abs_le.mpr ⟨neg_le.mp ((b _ i x).trans (le_max_left _ _)),?_⟩⟩
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 64*C^2) (n _ i x))).trans
    ((e _ i x).trans (le_max_right _ _))

open Kummer.Residual

/-- A point either lies in the regular region or has a shell with the
    B4 source bound and a controlled error from its radial model. -/
inductive Zone (C K u q e : ℝ) : Prop
  | regular (source : q ≤ K) (error : e ≤ K)
  | cap (d : Scale) (L : ℝ) (pos : 0 < u) (radius : u ≤ d.s)
      (source : q ≤ (C*(1+d.source))^2)
      (model : 1/(4*u) ≤ L) (error : e+L ≤ 1/(8*u))

def budget (C K : ℝ) := max 0 (2*K+64*C^2*K)

theorem Zone.bound {u q e : ℝ} (k : Zone C K u q e) :
    2*q + 64*C^2*e ≤ budget C K := by
  cases k with
  | regular h l =>
    exact le_max_of_le_right (add_le_add (by linarith only [h])
      (mul_le_mul_of_nonneg_left l (by positivity)))
  | cap d L p r s m z =>
    apply le_max_of_le_left
    have v : abs (|C| * (1+d.source)) ≤ |C| * (1+d.source) :=
      le_of_eq (abs_of_nonneg (by have := d.source_pos; positivity))
    have w := drift_cost v p r m z
    rw [add_sub_cancel_right,sq_abs,mul_pow,sq_abs] at w
    rw [mul_pow] at s
    linarith only [w,s]

end Ricci5.Barrier
