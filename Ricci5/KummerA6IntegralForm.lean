import Ricci5.KummerA6Action

/-! # From pointwise coercivity and continuous tests to the integrated L² pairing -/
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

theorem coercive {A : C(X,E →L[ℝ] E)} {η : ℝ}
    (h : ∀ x z, η * ‖z‖^2 ≤ ⟪A x z,z⟫) (u : Lp E 2 μ) :
    η * ‖u‖^2 ≤ ⟪action μ A u,u⟫ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,←integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜:=ℝ) u u).const_mul η)
    (L2.integrable_inner _ _)
  filter_upwards [action_ae A u] with x i
  rw [i,real_inner_self_eq_norm_sq]
  exact h _ _

theorem field (μ : Measure X) [IsFiniteMeasure μ] (u v : C(X,E)) :
    ⟪ContinuousMap.toLp 2 μ ℝ u,ContinuousMap.toLp 2 μ ℝ v⟫ =
      ∫ x, ⟪u x,v x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.coeFn_toLp (p:=2) (𝕜:=ℝ) μ,v.coeFn_toLp (p:=2) (𝕜:=ℝ) μ]
    with x h k
  rw [h,k]

theorem coefficient (μ : Measure X) [IsFiniteMeasure μ]
    (A : C(X,E →L[ℝ] F)) (u : C(X,E)) (v : C(X,F)) :
    ⟪action μ A (ContinuousMap.toLp 2 μ ℝ u),ContinuousMap.toLp 2 μ ℝ v⟫ =
      ∫ x, ⟪A x (u x),v x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [action_ae A (ContinuousMap.toLp 2 μ ℝ u),
    u.coeFn_toLp (p:=2) (𝕜:=ℝ) μ,v.coeFn_toLp (p:=2) (𝕜:=ℝ) μ] with x e h k
  rw [e,h,k]

end Spatial

end Ricci5.A6
