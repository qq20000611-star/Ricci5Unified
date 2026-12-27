import Ricci5.CapHeatPrimitives
import Ricci5.CapKernelMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! Pointwise ancient Liouville argument for a complete transverse space.
We place the time and second axial derivatives in L², never the original
field. The transverse kernel classification is an explicit elliptic input. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
open Ricci5.CapMoments
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} [μ.IsOpenPosMeasure] {c T : ℝ}

abbrev Profile (X E : Type*) := ℝ → ℝ → X → E

structure AncientDerivatives (μ : Measure X) (c T : ℝ) (u : Profile X E) where
  L : FibreOperator (Lp E 2 μ)
  t₁ : AxialPair L c T
  t₂ : AxialPair L c T
  z₂ : AxialPair L c T
  evolution : ∀ t≤T, ∀ z, t₂.W.value t z=t₁.W.time t z
  ut : Profile X E
  uz : Profile X E
  uzz : Profile X E
  time : ∀ t≤T, ∀ z x, HasDerivAt (fun r => u r z x) (ut t z x) t
  first : ∀ z x, HasDerivAt (fun y => u T y x) (uz T z x) z
  second : ∀ z x, HasDerivAt (fun y => uz T y x) (uzz T z x) z
  ct : ∀ t≤T, ∀ z, Continuous (ut t z)
  cz : ∀ z, Continuous (uzz T z)
  repT : ∀ t≤T, ∀ z, (ut t z) =ᵐ[μ] (t₁.W.value t z : X → E)
  repZ : ∀ z, (uzz T z) =ᵐ[μ] (z₂.W.value T z : X → E)

namespace AncientDerivatives
variable {u : Profile X E}
theorem time_zero (p : AncientDerivatives μ c T u) (hc : 0<c)
    (bound : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖u t z x‖≤M) (z : ℝ) : p.ut T z=0 := by
  have eq (s : ℝ) (hs : s≤T) : p.ut s z=p.ut T z := by
    apply Measure.eq_of_ae_eq (μ:=μ) _ (p.ct s hs z) (p.ct T le_rfl z)
    have h := p.repT s hs z
    rw [p.t₁.time_constant p.t₂ hc p.evolution z hs] at h
    exact h.trans (p.repT T le_rfl z).symm
  funext x
  obtain ⟨M,hM⟩ := bound x
  apply bounded_affine_past (T:=T) (M:=M) (f:=fun t => u t z x) _ (fun t ht => hM t ht z)
  intro t ht
  rw [←eq t ht]
  exact p.time t ht z x

theorem axial_zero (p : AncientDerivatives μ c T u) (hc : 0<c)
    (bound : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖u t z x‖≤M) (z : ℝ) : p.uzz T z=0 := by
  have eq (y : ℝ) : p.uzz T y=p.uzz T z := by
    apply Measure.eq_of_ae_eq (μ:=μ) _ (p.cz y) (p.cz z)
    have h := p.repZ y
    rw [p.z₂.axial_constant hc y z] at h
    exact h.trans (p.repZ z).symm
  funext x
  obtain ⟨M,hM⟩ := bound x
  apply bounded_quadratic (f:=fun r => u T r x) (v:=fun r => p.uz T r x) (M:=M)
    (fun r => p.first r x) _ (hM T le_rfl)
  intro r
  rw [←eq r]
  exact p.second r x
end AncientDerivatives

/-- The elliptic hypothesis refers only to admissible stationary sections on the fibre.
The modes and the testing fields may be expressed in an orthonormal frame. -/
structure StationaryModes (X E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  admissible : (X → E) → Prop
  act : (X → E) → X → E
  Z : Fin 3 → X → E
  classify : ∀ f, admissible f → act f=0 → ∃ r : Fin 3 → ℝ, ∀ x, f x=∑ i, r i • Z i x

theorem ancient_core_zero {u : Profile X E} (hc : 0<c) (p : AncientDerivatives μ c T u)
    (A : StationaryModes X E) (bound : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖u t z x‖≤M)
    (z : ℝ) (con : Continuous (u T z)) (ad : A.admissible (u T z))
    (eqn : ∀ x, p.ut T z x=c • p.uzz T z x + A.act (u T z) x)
    (limits : ∀ i, MaterialLimit μ (A.Z i) (u T z)) : u T z=0 := by
  apply material_kernel_zero (μ:=μ) (Z:=A.Z) con _ limits
  apply A.classify _ ad
  funext x
  have h := eqn x
  rw [p.time_zero hc bound z,p.axial_zero hc bound z,Pi.zero_apply,smul_zero,zero_add] at h
  exact h.symm

end Ricci5.Kummer.CapHeat
