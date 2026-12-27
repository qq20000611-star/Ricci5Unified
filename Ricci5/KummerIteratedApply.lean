import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Abel

/-! The exact Leibniz formula for a varying continuous linear map
applied to a varying vector. Only pointwise smoothness is required. -/
open Filter Topology
namespace Ricci5.Kummer.RealGeometry

theorem iterated_apply_sum {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → V →L[ℝ] W} {v : ℝ → V} {u : ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f u) (hv : ContDiffAt ℝ (⊤ : ℕ∞) v u) (n : ℕ) :
    iteratedDeriv n (fun t => f t (v t)) u =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) •
        (iteratedDeriv i f u) (iteratedDeriv (n-i) v u) := by
  induction n generalizing f v with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by simp
    have hn : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by simp
    have df : ContDiffAt ℝ (⊤ : ℕ∞) (deriv f) u := hf.derivWithin (by simp)
    have dv : ContDiffAt ℝ (⊤ : ℕ∞) (deriv v) u := hv.derivWithin (by simp)
    have eq : deriv (fun t => f t (v t)) =ᶠ[𝓝 u]
        (fun t => f t (deriv v t)) + (fun t => deriv f t (v t)) := by
      filter_upwards [(hf.of_le h1).eventually (by decide),
        (hv.of_le h1).eventually (by decide)] with t ht hs
      rw [deriv_clm_apply (ht.differentiableAt one_ne_zero)
        (hs.differentiableAt one_ne_zero), add_comm]
      rfl
    rw [iteratedDeriv_succ', eq.iteratedDeriv_eq n, Finset.sum_range_succ',
      iteratedDeriv_add ((hf.clm_apply dv).of_le hn) ((df.clm_apply hv).of_le hn),
      ih hf dv, Finset.sum_range_succ', ih df hv]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_smul, Finset.sum_add_distrib]
    nth_rw 3 [Finset.sum_range_succ]
    have sub : ∀ i ∈ Finset.range n, 1 ≤ n - i := by simp; omega
    simp only [Nat.add_sub_add_right]
    simp +contextual [← iteratedDeriv_succ', ← Nat.sub_sub, Nat.sub_add_cancel, sub]
    abel

end Ricci5.Kummer.RealGeometry
