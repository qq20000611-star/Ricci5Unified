import Ricci5.KummerWeightedDiagonal
import Ricci5.KummerPunctureDrive
import Ricci5.KummerKatoCore

/-! # Comparison of measured scalar components to the four geometric limits -/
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

inductive Comparison (p : Ultrafilter I) (α : ℝ) : (I → ℝ) → Prop
  | exterior {L : Cover} {A : E ≃L[ℝ] E} {a T l r c s : ℝ} {n : ℕ}
      {q : Tuning L A a T l r c n} {e : s*s=1} {u : I → Key n s → ℝ}
      {f : I → Field} {z : Y} {x : I → Y}
      (d : Global p α q e u f) (h : Tendsto x p (𝓝 z)) (m : z ∈ Puncture.exterior L T) :
      Comparison p α (fun i => f i (x i))
  | flat {T : ℝ} {f : I → Field} {z : Y} {x : I → Y}
      (d : Excluded p α T f) (h : Tendsto x p (𝓝 z)) (m : z ∈ domain T) :
      Comparison p α (fun i => f i (x i))
  | core (q : Kato.Core p) (a : q.Mark) {u : I → ℝ}
      (h : Tendsto u p (𝓝 (Real.sqrt (Kummer.CapHeat.matrixSquare (q.matrix a))))) :
      Comparison p α u
  | bound {u w : I → ℝ} {C : ℝ} (d : Comparison p α w)
      (h : ∀ᶠ i in p, |u i| ≤ C * |w i|) : Comparison p α u
  | add {u w : I → ℝ} (d : Comparison p α u) (h : Comparison p α w) :
      Comparison p α (fun i => u i + w i)
  | zero : Comparison p α 0

theorem Comparison.tends (k : Fraction α) (d : Comparison p α U₀) : Tendsto U₀ p (𝓝 0) := by
  induction d with
  | exterior h e m => exact h.observation k e m
  | flat h e m => exact h.zero k e m
  | core q a h => simpa only [q.zero a,Real.sqrt_zero] using h
  | @bound u w C _ b ih =>
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t : Tendsto (fun i => C * |w i|) p (𝓝 0) := by
      simpa only [abs_zero,mul_zero] using ih.abs.const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (b.mono fun _ h => (Real.norm_eq_abs _).trans_le h) t
  | add _ _ i j => simpa only [add_zero] using i.add j
  | zero => exact tendsto_const_nhds

omit [Kummer.FlatShape] in
theorem Comparison.sum {R₀ : Type*} [Fintype R₀] {v : R₀ → I → ℝ}
    (d : ∀ j, Comparison p α (v j)) : Comparison p α (fun i => ∑ j, v j i) := by
  classical
  suffices ∀ s : Finset R₀, Comparison p α (fun i => ∑ j ∈ s, v j i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert j s h ih => simp only [Finset.sum_insert h]; exact (d j).add ih

end Ricci5.Weighted
