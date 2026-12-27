import Ricci5.KummerOuterGlobal

/-! # Global limit exclusion with the same control count as the last-scale sampling theorem -/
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

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

open A6.Time
variable {A : E ≃L[ℝ] E} {l : ℝ}

theorem global_exclusion (B : Cover) (h : Aligned A) (p : (B.Λ : Set E) ⊆ periods A)
    (e : Ramp 0 T l r) (v : a ∈ Ioo 0 Real.pi) (g : s*s = 1) (d : Key n s → ℝ)
    (b : (n:ℝ) < c) (u : Early B T F (pulse l r (drive h T a g d)))
    (w : TipLimit A a T c M F) :
    d = 0 ∧ ∀ z : Y, z.1 ∈ Ico 0 T → 0 < B.radius.ρ z.2 → F z = 0 := by
  have j := (drive_spec h T a g d).1
  have k := drive_rank h g d v b (w.recover h u j p e)
  refine ⟨k,?_⟩
  intro z o m
  rw [u.exact j p e o m,k]
  simp [ramped,drive]

theorem paired (B : Cover) (h : Aligned A) (p : (B.Λ : Set E) ⊆ periods A)
    (e : Ramp 0 T l r) (v : a ∈ Ioo 0 Real.pi) (g : s*s = 1)
    (b : (n:ℝ) < c) (j : c < n+1) :
    (∀ d : Key n s → ℝ, ∀ F M, Early B T F (pulse l r (drive h T a g d)) →
      TipLimit A a T c M F → d = 0 ∧ ∀ z : Y, z.1 ∈ Ico 0 T → 0 < B.radius.ρ z.2 → F z = 0) ∧
    (∀ F M d, Ancient (-1) F → Power F d c M → Transforms inversion s F →
      (∀ i, F (-2,(testPoints n s i).val) = 0) →
      ∀ z : Y, z.1 < -1 → 0 < radius 0 z → F z = 0) ∧
    (∀ F M, Ancient 0 F → Power F 0 c M → ∀ z : Y, z.1 < 0 → 0 < radius 0 z → F z = 0) :=
  ⟨fun d _ _ => global_exclusion B h p e v g d b,
    fun _ _ _ m l₀ q r₀ _ => last_scale m l₀ j q r₀,fun _ _ m l₀ _ => punctured m l₀ b j⟩

end Ricci5.Outer
