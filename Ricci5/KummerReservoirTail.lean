import Ricci5.KummerGlassClosed
import Ricci5.KummerLoopProjection

/-! # The closed convex limit of the tails of a family of solution sets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reservoir

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {I : Type*} {l : Filter I} {S : I → Set X} {x : X}

def pool (l : Filter I) (S : I → Set X) : Set X :=
  {x | ∀ D, IsClosed D → Convex ℝ D → (∀ᶠ i in l, S i ⊆ D) → x ∈ D}

theorem closed : IsClosed (pool l S) := by
  have e : pool l S = ⋂ (D : Set X) (_ : IsClosed D) (_ : Convex ℝ D)
      (_ : ∀ᶠ i in l, S i ⊆ D), D := by ext; simp [pool]
  rw [e]
  exact isClosed_iInter fun _ => isClosed_iInter fun a =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => a

theorem convex : Convex ℝ (pool l S) :=
  fun _ a _ b _ _ i j d D c v h => v (a D c v h) (b D c v h) i j d

theorem member [l.NeBot] (h : ∀ᶠ i in l, x ∈ S i) : x ∈ pool l S := by
  intro D _ _ q
  obtain ⟨_,m,n⟩ := (h.and q).exists
  exact n m

theorem captures {p : Filter I} [p.NeBot] {u : I → X}
    (a : p ≤ l) (b : Tendsto u p (𝓝 x)) (c : ∀ᶠ i in p, u i ∈ S i) : x ∈ pool l S := by
  intro D d _ h
  exact d.mem_of_tendsto b (c.and (h.filter_mono a) |>.mono fun _ q => q.2 q.1)

theorem holds {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (a : x ∈ pool l S) (g : X →ₗ[ℝ] Y) (h : Continuous g) {D : Set Y}
    (d : IsClosed D) (v : Convex ℝ D) (q : ∀ᶠ i in l, ∀ y ∈ S i, g y ∈ D) : g x ∈ D :=
  a (g ⁻¹' D) (d.preimage h) (v.linear_preimage g) (q.mono fun _ t _ u => t _ u)

theorem estimate (a : x ∈ pool l S) (g : X →ₗ[ℝ] Field) (h : Continuous g)
    {T M α : ℝ} {D : Set Y} (m : Glass.Window T D) (k : Fraction α)
    (q : ∀ᶠ i in l, ∀ y ∈ S i, Glass.Estimate D T α M (g y)) :
    Glass.Estimate D T α M (g x) :=
  holds a g h (Glass.closed m k) (Glass.convex m) q

end Ricci5.Reservoir
