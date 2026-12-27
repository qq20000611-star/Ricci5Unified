import Ricci5.KummerA2Radius

/-! # Small clipped parabolic boxes and their enlarged coordinate paths -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Patch (r : Radius) (T t : ℝ) (D : Set Y) : Prop where
  pos : 0 < t
  slab : D ⊆ AxisHeat.slab T
  radial : ∀ z ∈ D, r.ρ z.2 ≤ 2*t
  diam : ∀ z ∈ D, ∀ y ∈ D, Near z y (t/4)

variable {r : Radius} {D : Set Y} {F : Field} {T t h a M : ℝ} {z y : Y}

theorem small_patch (r : Radius) (T : ℝ) (z : Y) (p : 0 < r.ρ z.2) :
    Patch r T (r.ρ z.2) (box T z (r.ρ z.2 / 8)) := by
  refine ⟨p,fun _ v => v.1,fun x u => ?_,fun x u y v => ?_⟩
  · linarith [r.shift u.2]
  exact (u.2.symm.join v.2).mono (by linarith)

namespace Patch
variable (v : Patch r T t D)
include v

theorem path (x : z ∈ D) (q : h ≤ t/4) (w : E) (j : ‖w-z.2‖ ≤ 6*h) :
    r.ρ w ≤ 4*t := by linarith [r.lip z.2 w,v.radial _ x,v.pos]

theorem osc (p : 0 < a) (m : 0 ≤ M)
    (e : ∀ ⦃z⦄, z ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → h ≤ t/4 → Near z y h →
      |F y-F z| ≤ M * h^a) : Osc D F a M := by
  intro z x y l h d j
  rcases le_total h (t/4) with q|q
  · exact e x l d q j
  have b : 0 < t/4 := by linarith [v.pos]
  exact (e x l b le_rfl (v.diam z x y l)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow b.le q p.le) m)

theorem tick (p : 0 < a) (m : 0 ≤ M)
    (e : ∀ ⦃z⦄, z ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → h ≤ t/4 → Near z y h →
      y.2 = z.2 → |F y-F z| ≤ M * h^a) : Tick D F a M := by
  intro z x y l h d j g
  rcases le_total h (t/4) with q|q
  · exact e x l d q j g
  have b : 0 < t/4 := by linarith [v.pos]
  exact (e x l b le_rfl (v.diam z x y l) g).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow b.le q p.le) m)
end Patch

end Ricci5.Kummer.AxisHeat
