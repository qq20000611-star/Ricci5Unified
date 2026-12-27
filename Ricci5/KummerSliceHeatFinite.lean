import Ricci5.KummerSliceHeatWriter

/-! # Finite sums of slice measurements and projection of a prescribed source -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {X J : Type} [TopologicalSpace X] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

variable {v w₀ : Section X J} {q : Reader S} {μ : Measure E} [IsFiniteMeasure μ]

theorem LinearFeedback.total {I : Type*} [Fintype I] {R : I → Section X J → Section X J}
    (h : ∀ i, LinearFeedback S (R i)) :
    LinearFeedback S (fun v => ∑ i, R i v) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ι L u q a m z d t j
    apply (Uniform.total fun i => (h i).bounded q _ m _ d t j).congr
    exact Eventually.of_forall fun _ _ => by simp [Frame.view,Finset.sum_apply]
  · intro v w l r p e
    simp only [Pi.sub_apply,Finset.sum_apply,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).sub l r e
  intro v l a p e
  simp only [Pi.smul_apply,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).scale v l a e

theorem single_local (m : 0 ≤ T) (q : Uniform (single T m) α (fun _ => F) z) :
    Local T α F z := by
  obtain ⟨D,h,M,p,g⟩ := q
  have e := g ()
  simp only [single,mul_one] at e
  exact ⟨_,inter_mem h self_mem_nhdsWithin,_,p,e⟩

theorem Reader.value (q : Reader S) (k : Fraction α) (m : 0 ≤ T) (e : q.o = none)
    (r : Cover.Forcing S v) : Global (single T m) α (fun _ => q.read v) := by
  have a : Supported (single T m) (fun _ => q.read v) q.support :=
    ⟨q.active.1,fun _ z b g => q.active.2 z b (left_ne_zero_of_mul (show q.φ z * _ ≠ 0 from g))⟩
  apply a.global q.compact k
  intro z b
  apply uniform_single
  unfold Reader.read
  rw [e,first]
  exact (q.coeff z b).mul (r q.frame q.mem z (q.target b) (q.active.1 b) q.c)

theorem Writer.zeroth (b : Writer S) (q : Reader S) (μ : Measure E) [IsFiniteMeasure μ]
    (k : Fraction α) (m : 0 ≤ T) (e : q.o = none) (r : Cover.Forcing S v) :
    Cover.Forcing S (b.send q μ v) := by
  intro a j z d t l
  exact single_local m (b.output ((q.value k m e r).convolve k μ) a j z d t l)

end Ricci5.SliceHeat
