import Ricci5.KummerA3Differences
import Ricci5.CapKernelMoments

/-! # The stationary condition and annihilation by the transported density tests -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N] [BorelSpace N] [SecondCountableTopology N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}
variable {ι : Type*} [Fintype ι] {σ C B : ℝ}

/-- The additional stationary assumption in A3. It concerns all decaying
    stationary fields, even those for which square integrability is unknown. -/
structure Kernel (M : Operator a E) (σ : ℝ) (ι : Type*) [Fintype ι] where
  Z : ι → N → E
  stationary : ∀ f : N → E, Continuous f →
    (∃ K : ℝ, ∀ x, ‖f x‖ ≤ K * a.R x ^ (-σ)) → M.slice f 0 →
    ∃ r : ι → ℝ, ∀ x, f x = ∑ i, r i • Z i x

open scoped RealInnerProductSpace

def Orthogonal (a : End N) (Z u : N → E) :=
  Integrable (fun x => ⟪Z x,u x⟫) a.μ ∧ ∫ x, ⟪Z x,u x⟫ ∂a.μ = 0

variable [a.μ.IsOpenPosMeasure]

theorem ancient_liouville (k : Kernel M σ ι) (hc : 0 < c) {u : PointHeat M c T}
    (p : PointHeat.Estimates u σ C)
    (b : ∀ t ≤ T, ∀ z x, ‖u.val t z x‖ ≤ B * a.R x ^ (-σ))
    (lim : ∀ i, Orthogonal a (k.Z i) (u.val T 0)) :
    ∀ t ≤ T, ∀ z, u.val t z = 0 := by
  have hb : u.Bounded := fun x => ⟨_,fun s hs z => b s hs z x⟩
  intro s hs z
  rw [p.constant_value hc hb hs z 0]
  refine modes_separate (μ:=a.μ) (Z:=k.Z) (u.con T le_rfl 0) (k.stationary _ (u.con T le_rfl 0)
    ⟨B,b T le_rfl 0⟩ ?_) (fun j => (lim j).1) (fun j => (lim j).2)
  have h := (u.slice T le_rfl 0).equation
  rw [p.time_zero hc hb le_rfl 0, p.axial₂_zero hc hb le_rfl 0] at h
  simpa only [Pi.zero_apply,smul_zero,sub_zero] using! h

end Core
end Ricci5.Kummer.MovingCap
