import Ricci5.KummerA6Multiplier

/-! # Bilinearity and continuity of the coefficient action in operator norm -/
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

def linear (μ : Measure X) : C(X,E →L[ℝ] F) →ₗ[ℝ] Lp E 2 μ →ₗ[ℝ] Lp F 2 μ := by
  refine LinearMap.mk₂ ℝ act ?_ ?_ ?_ ?_
  · intro A B u
    apply Lp.ext
    filter_upwards [ae (A+B) u,ae A u,ae B u,Lp.coeFn_add (act A u) (act B u)] with x h i j k
    rw [h,k,Pi.add_apply,i,j]
    rfl
  · intro r A u
    apply Lp.ext
    filter_upwards [ae (r • A) u,ae A u,Lp.coeFn_smul r (act A u)] with x h i j
    rw [h,j,Pi.smul_apply,i]
    rfl
  · intro A u v
    apply Lp.ext
    filter_upwards [ae A (u+v),ae A u,ae A v,Lp.coeFn_add (act A u) (act A v),
      Lp.coeFn_add u v] with x h i j k l
    rw [h,k,Pi.add_apply,i,j]
    rw [l,Pi.add_apply,map_add]
  · intro r A u
    apply Lp.ext
    filter_upwards [ae A (r • u),ae A u,Lp.coeFn_smul r (act A u),
      Lp.coeFn_smul r u] with x h i j k
    rw [h,j,Pi.smul_apply,i]
    rw [k,Pi.smul_apply,map_smul]

def action (μ : Measure X) : C(X,E →L[ℝ] F) →L[ℝ] Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  by
    let L := linear (E:=E) (F:=F) μ
    have h : ∀ A u, ‖L A u‖ ≤ 1 * ‖A‖ * ‖u‖ := by
      intro A u
      rw [one_mul]
      exact act_bound A u
    exact LinearMap.mkContinuous₂ (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ)
      (E:=C(X,E →L[ℝ] F)) (F:=Lp E 2 μ) (G:=Lp F 2 μ) L 1 h

theorem action_ae (A : C(X,E →L[ℝ] F)) (u : Lp E 2 μ) :
    ⇑(action μ A u) =ᵐ[μ] fun x => A x (u x) := ae A u

theorem norm_action (μ : Measure X) (A : C(X,E →L[ℝ] F)) :
    ‖action μ A‖ ≤ ‖A‖ := ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg A) (fun u => act_bound A u)

end Spatial

end Ricci5.A6
