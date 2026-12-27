import Ricci5.KummerOuterDirection
import Ricci5.KummerOuterPolynomial

/-! # Triangular separation of terminal coefficients from directional vanishing -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def synthesis (A : E ≃L[ℝ] E) (a : ℝ) (d : Key n s → ℝ) (x : E) :=
  ∑ p, d p * mode A a s p.val x

def orderLimit (a : ℝ) (d : Key n s → ℝ) (j : ℕ) (p : Key n s) :=
  if weightOf p.val = j then d p * dominant a s p.val else 0

def FlatTo (A : E ≃L[ℝ] E) (a : ℝ) (n : ℕ) (f : E → ℝ) :=
  ∀ x : Ix → ℝ, (∀ i, 0 < x i) → ∀ j ≤ n,
    Tendsto (fun r : ℝ => f (ray A a x r) / r ^ j) (𝓝[>] 0) (𝓝 0)

theorem slice_limit (d : Key n s → ℝ) (j : ℕ)
    (b : ∀ p : Key n s, weightOf p.val < j → d p = 0)
    (A : E ≃L[ℝ] E) (a : ℝ) (x : Ix → ℝ) (p : Key n s) :
    Tendsto (fun r : ℝ => d p * mode A a s p.val (ray A a x r) / r^j) (𝓝[>] 0)
      (𝓝 (orderLimit a d j p * ∏ i, x i ^ p.val i)) := by
  have l := (ray_leading A a s p.val x).const_mul (d p)
  rcases lt_trichotomy (weightOf p.val) j with h|h|h
  · simp [orderLimit,b p h]
  · subst j; simpa only [orderLimit,ite_true,← mul_div_assoc,mul_assoc] using! l
  have v : Tendsto (fun r : ℝ => r ^ (weightOf p.val-j)) (𝓝[>] 0) (𝓝 0) := by
    have k : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [zero_pow (Nat.sub_pos_of_lt h).ne'] using k.pow (weightOf p.val-j)
  simp only [orderLimit,h.ne',ite_false,zero_mul]
  refine (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [mul_zero] using l.mul v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r e
  have t : 0 < r := e
  rw [pow_sub₀ _ t.ne' h.le]
  field_simp

theorem independent (d : Key n s → ℝ) (a₀ : a ∈ Set.Ioo 0 Real.pi)
    (b : FlatTo A a n (synthesis A a d)) : d = 0 := by
  have k (j : ℕ) : ∀ p : Key n s, weightOf p.val < j → d p = 0 := by
    induction j with
    | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
    | succ j ih =>
      intro p h
      by_cases q : weightOf p.val < j
      · exact ih _ q
      have r : weightOf p.val = j := by omega
      have u : orderLimit a d j = 0 := by
        apply separate
        intro x e
        have l := tendsto_finsetSum Finset.univ fun p _ => slice_limit d j ih A a x p
        apply tendsto_nhds_unique l
        simpa only [synthesis,Finset.sum_div] using! b x e j (r ▸ p.property.1)
      have w := congrFun u p
      simp only [orderLimit,r,ite_true,Pi.zero_apply] at w
      exact (mul_eq_zero.mp w).resolve_right (dominant_ne a₀ _ _)
  exact funext fun p => k _ p (Nat.lt_succ_self _)

end Ricci5.Outer
