import Ricci5.KummerScalarProductBounds
import Ricci5.KummerForwardLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exact Leibniz formula for parameter derivatives preserves a
common scale factor in the spatial Hölder estimate. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

theorem box_scale_nonneg {U : Set E} {s α M a : ℝ} {f : E → ℝ}
    (h : Box U s α f M) (ha : 0 ≤ a) : Box U s α (fun x => a * f x) (a * M) := by
  refine ⟨mul_nonneg ha h.nonneg,?_,?_⟩
  · intro x hx
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (h.sup x hx) ha
  · intro x hx y hy
    rw [← mul_sub,abs_mul,abs_of_nonneg ha,mul_left_comm,mul_assoc a M]
    exact mul_le_mul_of_nonneg_left (h.osc x hx y hy) ha

theorem box_sum_range {U : Set E} {s α : ℝ} {M : ℕ → ℝ} {f : ℕ → E → ℝ}
    (hs : 0 ≤ s) (h : ∀ i, Box U s α (f i) (M i)) (m : ℕ) :
    Box U s α (fun x => ∑ i ∈ Finset.range m, f i x) (∑ i ∈ Finset.range m, M i) := by
  induction m with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact ⟨le_rfl,by simp,by simp⟩
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h k) hs

theorem box_product_jet {U : Set E} {s α ε u : ℝ} {f g : ℝ → E → ℝ} {M C : ℕ → ℝ}
    (hs : 0 ≤ s)
    (hf : ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => f t x) u)
    (hg : ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => g t x) u)
    (bf : ∀ n, Box U s α (fun x => iteratedDeriv n (fun t => f t x) u) (M n))
    (bg : ∀ n, Box U s α (fun x => iteratedDeriv n (fun t => g t x) u) (C n * ε))
    (n : ℕ) :
    Box U s α (fun x => iteratedDeriv n (fun t => f t x * g t x) u)
      (2 * scalarProductCost M C n * ε) := by
  let F (i : ℕ) (x : E) := (n.choose i : ℝ) * iteratedDeriv i (fun t => f t x) u *
    iteratedDeriv (n-i) (fun t => g t x) u
  have h (i : ℕ) : Box U s α (F i) (2 * ((n.choose i : ℝ) * M i * C (n-i)) * ε) := by
    rw [show 2 * ((n.choose i : ℝ) * M i * C (n-i)) * ε =
      2 * ((n.choose i : ℝ) * M i) * (C (n-i) * ε) by ring]
    exact (box_scale_nonneg (bf i) (Nat.cast_nonneg _)).mul (bg (n-i)) hs
  rw [scalarProductCost,Finset.mul_sum,Finset.sum_mul]
  apply (box_sum_range hs h (n+1)).of_eqOn
  intro x hx
  exact (iteratedDeriv_mul (n := n) ((hf x hx).of_le (by simp))
    ((hg x hx).of_le (by simp))).symm

end Ricci5.Kummer.RealGeometry
