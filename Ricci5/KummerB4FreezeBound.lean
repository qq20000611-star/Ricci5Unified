import Ricci5.KummerB4StretchBound

/-! # Comparison with a frozen product and with flat coefficients -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X}
theorem stretch_zero (x : Space X) : stretch 0 x = up (v x) := by
  simp [stretch_apply,up_v]

theorem frozen_zero {G : Jet (Space X)} {k : ℝ} (h : G.Orthogonal k) :
    G.slow 0 = G.leaf.product k := by
  apply jet_ext
  · intro x y; rw [Jet.slow_val,Jet.product_val,block_apply,h.full]
  · intro x y z
    rw [Jet.slow_d,stretch_zero,Jet.product_d,←Jet.leaf_d]
    conv => lhs; rw [decompose y,decompose z]
    simp [h.fixed,h.fixed',up_v]
  · intro x y v₁ v₂
    rw [Jet.slow_dd,stretch_zero,stretch_zero,Jet.product_dd,←Jet.leaf_dd]
    conv => lhs; rw [decompose v₁,decompose v₂]
    simp [h.fixed₂,h.fixed₂',up_v]

theorem Bounds.against_product (h : z.Bounds d m) (p : Small l)
    (o : ∀ i, (z.g i).Orthogonal (z.k i)) :
    Nearby d l (z.stretched l) (fun i => (z.g i).leaf.product (z.k i)) := by
  have n := (Nearby.refl h.slice.left p.nonneg).pair
    (Nearby.toZero (H.fixed d p.nonneg) p.le)
  have e := n.map (P:=fun v => v.1.slow v.2) (by fun_prop)
  simpa only [frozen_zero (o _),fixed] using! e

theorem against_constant {u : I → ℝ} {A : Points I → Form (Space X)}
    (p : Small l) (h : Nearby d u z.g (fun i => Jet.const (A i))) :
    Nearby d u (z.stretched l) (fun i => Jet.const (A i)) := by
  have e := (h.pair (Nearby.refl (p.fixed d) h.dist.nonneg)).map
    (P:=fun v => v.1.slow v.2) (by fun_prop)
  simpa only [Jet.slow_const,fixed] using! e

end SliceData

end Ricci5.Kummer.Residual
