import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! A sequence of successive derivatives on an open parameter interval
determines all iterated derivatives without restrictions on the values
of the family outside that interval. -/
open Set Filter Topology
namespace Ricci5.Kummer.RealGeometry

theorem deriv_tower {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → ℝ → X} {U : Set ℝ} (hu : IsOpen U)
    (d : ∀ n b, b ∈ U → HasDerivAt (F n) (F (n+1) b) b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (F 0) U ∧ ∀ n, EqOn (iteratedDeriv n (F 0)) (F n) U := by
  have diff (k : ℕ) : DifferentiableOn ℝ (F k) U :=
    fun b hb => (d k b hb).differentiableAt.differentiableWithinAt
  have order (m : ℕ) : ∀ k, ContDiffOn ℝ m (F k) U := by
    induction m with
    | zero =>
      intro k
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (diff k).continuousOn
    | succ m ih =>
      intro k
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hu]
      exact ⟨diff k, by simp, (ih (k+1)).congr (fun b hb => (d k b hb).deriv)⟩
  refine ⟨contDiffOn_infty.mpr (fun m => order m 0), ?_⟩
  intro n
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    intro a _
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    intro b hb
    apply HasDerivAt.deriv
    apply (d n b hb).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hb] with a ha
    exact ih ha

end Ricci5.Kummer.RealGeometry
