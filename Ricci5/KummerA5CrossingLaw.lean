import Ricci5.KummerA5Branch
import Ricci5.KummerA4Simple

/-! # Uniform crossing law relative to the exact moving seed, with signed coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {A M c x t d : ℝ}

def SeedCrossing (p : Params) (b : Pattern) (c x t d : ℝ) :=
  |(seedAt p b c x t-c)/par p t-x| < d ∧
  ∀ A : ℝ, 0 < A → ∀ y ∈ segment x d, seed p b A 0 .v (t,c+par p t*y) = 0 ↔
    c+par p t*y = seedAt p b c x t

theorem rootAt_zero (p : Params) (b : Pattern) (A c x : ℝ) :
    rootAt A (0 : Errors p b) c x = seedAt p b c x := by
  ext t; simp only [rootAt,relative,smul_zero,seedAt]

theorem seed_crossing (m : 0 ≤ M) (h : ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
    IsCrossing A e c x t d) : SeedCrossing p b c x t d := by
  have l (A : ℝ) (v : 0 < A) := h A v 0 (by rw [norm_zero]; exact mul_nonneg m v.le)
  constructor
  · simpa only [rootAt_zero] using (l 1 zero_lt_one).1
  intro A v y s
  simpa only [corrected,fields,Pi.add_apply,Pi.zero_apply,Space.raw_zero,add_zero,rootAt_zero]
    using (l A v).2 y s

structure CrossingLaw (p : Params) (b : Pattern) (c x M : ℝ) : Prop where
  window : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ →
    ∀ᶠ t in 𝓝[<] p.T, SeedCrossing p b c x t d ∧
      ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A → IsCrossing A e c x t d
  continuous : ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
    ContinuousAt (rootAt A e c x) t
  displacement : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T,
    |seedAt p b c x t - (c+par p t*x)| ≤ C*(p.T-t)^(((gain b:ℝ)+1)/2) ∧
    ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
      |rootAt A e c x t - seedAt p b c x t| ≤ C*M*(p.T-t)^((1:ℝ)+p.β/2)
  transverse : ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A →
    ∀ e : Errors p b, ‖e‖ ≤ M*A →
      A*m*par p t^(p.n-1) ≤ |corrected A e 0 .z (t,rootAt A e c x t)| ∧
      A*m*par p t^p.k ≤ |corrected A e 1 .v (t,rootAt A e c x t)|
  coefficients : slopeAt p b c x = b.lead c p.n * deriv (H p.a p.n) x ∧
    heightAt p b c x = b.lead c p.k * H p.a p.k x ∧
    slopeAt p b c x ≠ 0 ∧ heightAt p b c x ≠ 0
  limit : ∀ D ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A →
    ∀ e : Errors p b, ‖e‖ ≤ M*A → ∀ s ∈ Icc (-D) D,
      dist (signedPair p b c x s) (across A e c x t s) < ε

theorem crossing_law (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (m : 0 ≤ M) :
    CrossingLaw p b c x M := by
  refine ⟨?_,continuous_branches a z M,shifts a z m,Mirror.transverse a z M,
    signed_formula a z,fun D _ v => crossing_uniform a z M D v⟩
  obtain ⟨d,i,h⟩ := crossing_unique a z M
  exact ⟨d,i,fun r l s => (h r l s).mono fun _ v => ⟨seed_crossing m v,v⟩⟩

end Ricci5.Kummer.Terminal
