import Ricci5.KummerA6ClassicalTests

/-! # Identification of a weak solution with a classical one from interior spatial testing -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Spatial
open Young Divergence
open scoped RealInnerProductSpace
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure X}

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  {a b η : ℝ} {u v : ℝ → J}

variable {d : Data X J E F} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem Strip.identify (h : Strip d μ a b u)
    (k : ContinuousCoefficients d a b) (p : 0 < η) (e : Positive d a b η)
    (z : u a = v a) (c : ContinuousOn (d.val ∘ v) (Icc a b))
    (q : ContinuousOn v (Ioo a b))
    {r : ℝ → C(X,E)} (m : ContinuousOn r (Ioo a b))
    (f : ∀ t ∈ Ioo a b, HasDerivAt (d.val ∘ v) (r t) t)
    {s : Set J} (j : Dense s) (g : ∀ w ∈ s, ∀ t ∈ Ioo a b,
      (∫ x, ⟪d.val w x,r t x⟫ ∂μ) = d.eval μ v w t) :
    EqOn u v (Icc a b) := by
  refine h.unique ⟨c,?_⟩ k p e z
  intro x y i l n
  have w : Icc x y ⊆ Ioo a b := fun _ h => ⟨lt_of_lt_of_le i h.1,lt_of_le_of_lt h.2 n⟩
  have o := Icc_subset_Icc i.le n.le
  exact classical l.le ⟨k.A.mono o,k.B.mono o,k.D.mono o,k.source.mono o⟩
    (q.mono w) (m.mono w) (fun t u => f _ (w u)) j
    (fun z u t v => g z u _ (w (Ioo_subset_Icc_self v)))

end Spatial

end Ricci5.A6
