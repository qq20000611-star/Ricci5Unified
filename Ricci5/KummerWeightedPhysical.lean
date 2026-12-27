import Ricci5.KummerWeightedSeen
import Ricci5.KummerWeightedInverse
import Ricci5.KummerOuterPhysical

/-! # Finite physical controls indexed by all permitted caloric jets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

open Puncture Outer
variable [Kummer.FlatShape] {v : I → Sample J} {Q₀ : Coeff J} {U₀ : I → ℝ}

open A6.Time
variable {n : ℕ} {c a : ℝ}

theorem tuning (h : a ∈ Ioo 0 Real.pi) (t : 0 < T) (r : (n:ℝ) < c) (u : c < n+1) :
    Tuning physical angles a T (T/4) (T/2) c n :=
  ⟨aligned,(cell_periods aligned).subset,⟨by linarith,by linarith,by linarith⟩,h,r,u⟩

def parity (w : Bool) : ℝ := if w then -1 else 1

omit [Kummer.FlatShape] in
theorem parity_sq (w : Bool) : parity w * parity w = 1 := by
  cases w <;> norm_num [parity]

abbrev Controls (J : Type) (n : ℕ) (odd : J → Bool) := (j : J) → Key n (parity (odd j)) → ℝ

open SliceHeat
variable {X G : Type} [TopologicalSpace X] [Fintype J] [Group G] {odd : J → Bool}
  (B₁ : A → Problem X J G (Controls J n odd) S α)
  (q : Tuning physical angles a T (T/4) (T/2) c n)

structure Models : Prop where
  exterior : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
    ∀ w : (Problem.family B₁).Sequence p, ∀ j : J, ∃ f : ℕ → Field,
      Global p α q (parity_sq (odd j)) (fun i => (w.field i).1 j) f
  charts : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
    ∀ w : (Problem.family B₁).Sequence p, ∀ x : ℕ → S, ∀ b,
      (∀ᶠ i in p, (Test.track w.tests x i).initial = b) →
      (∃ Q, Sample.Limits p α (Test.track w.tests x) b Q) ∧ Visible p α (Test.track w.tests x) b

theorem Models.rigidity (k : Fraction α) (h : Models B₁ q) : (Problem.family B₁).Rigidity := by
  intro p t w
  constructor
  · have l : Tendsto (fun i => (w.field i).1) p (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro j
      obtain ⟨_,f⟩ := h.exterior p t w j
      exact (f.zero k).1
    exact tendsto_zero_iff_norm_tendsto_zero.mp l
  intro x b e
  obtain ⟨⟨Q,g⟩,v⟩ := h.charts p t w x b e
  exact ⟨⟨Q,g⟩,v.null k g⟩

theorem Models.solve [CompactSpace X] [T2Space X] [Fintype G] (k : Fraction α)
    (h : Models B₁ q) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ a, |(B₁ a).size| ≤ δ → ∀ f M,
      (B₁ a).D.Source f → f ∈ invariant (B₁ a).action → 0 ≤ M → (B₁ a).source f M →
      (B₁ a).SolutionBound f (C*M) :=
  Problem.inverse B₁ k (h.rigidity B₁ q k)

end Ricci5.Weighted
