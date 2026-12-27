import Ricci5.KummerA6ClassicalPaths
import Ricci5.KummerA6SpatialEnergy

/-! # Testing a solution that is classically differentiable in the spatial supremum norm -/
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

variable (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {d : Data X J E F} {t : ℝ} {r : ℝ → C(X,E)}

theorem mass_derivative (w : J) {z : C(X,E)}
    (p : HasDerivAt (d.val ∘ u) z t) :
    HasDerivAt (d.mass μ u w) (∫ x, ⟪d.val w x,z x⟫ ∂μ) t := by
  have h := Young.compose (pair ((d.system μ).inc w))
    (Young.compose (ContinuousMap.toLp 2 μ ℝ) p)
  rw [←field μ]
  rw [show d.mass μ u w = _ from (funext (d.mass_eq μ u w)).symm]
  exact h

theorem eval_cont (k : ContinuousCoefficients d a b) (c : ContinuousOn u (Icc a b))
    (w : J) : ContinuousOn (d.eval μ u w) (Icc a b) := by
  rw [show d.eval μ u w = _ from (funext (d.eval_eq μ u w)).symm]
  exact ((k.regular μ).rhs c).clm_apply continuousOn_const

variable {μ}

theorem classical (i : a ≤ b) (k : ContinuousCoefficients d a b) (c : ContinuousOn u (Icc a b))
    (m : ContinuousOn r (Icc a b)) (e : ∀ t ∈ Icc a b, HasDerivAt (d.val ∘ u) (r t) t)
    {s : Set J} (j : Dense s) (g : ∀ w ∈ s, ∀ t ∈ Ioo a b,
      (∫ x, ⟪d.val w x,r t x⟫ ∂μ) = d.eval μ u w t) : Weak d μ a b u := by
  obtain ⟨C,h⟩ := smooth_path m e
  refine ⟨c,⟨1,C,by norm_num,h⟩,s,j,?_⟩
  intro w hw
  apply Time.Weak.of_deriv i _ (eval_cont μ k c w)
  · intro t ht
    rw [←g _ hw _ ht]
    exact mass_derivative μ w (e _ (Ioo_subset_Icc_self ht))
  · exact fun t ht => (mass_derivative μ w (e _ ht)).continuousAt.continuousWithinAt

end Spatial

end Ricci5.A6
