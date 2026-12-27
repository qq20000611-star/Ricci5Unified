import Ricci5.KummerA6SpatialWeak

/-! # Energy uniqueness for weak solutions with continuous spatial coefficients -/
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

theorem Weak.unique (h : Weak d μ a b u) (j : Weak d μ a b v)
    (k : ContinuousCoefficients d a b) (p : 0 < η) (e : Positive d a b η) (z : u a = v a) :
    EqOn u v (Icc a b) :=
  (e.elliptic μ p).unique (k.regular μ) h.solution j.solution z

structure Strip (d : Data X J E F) (μ : Measure X) (a b : ℝ) (u : ℝ → J) : Prop where
  trace : ContinuousOn (d.val ∘ u) (Icc a b)
  eqn : ∀ s r : ℝ, a < s → s < r → r < b → Weak d μ s r u

theorem Strip.local (h : Strip d μ a b u) : Local (d.system μ) a b u :=
  ⟨(ContinuousMap.toLp 2 μ ℝ).continuous.comp_continuousOn h.trace,
    fun _ _ i l m => (h.eqn _ _ i l m).solution⟩

theorem Strip.unique (h : Strip d μ a b u) (j : Strip d μ a b v)
    (k : ContinuousCoefficients d a b) (p : 0 < η) (e : Positive d a b η) (z : u a = v a) :
    EqOn u v (Icc a b) :=
  (e.elliptic μ p).local_unique (k.regular μ) h.local j.local z

end Spatial

end Ricci5.A6
