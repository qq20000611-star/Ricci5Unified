import Ricci5.KummerB4HeatLocal

/-! # Short pairs use the chart and long pairs use the value at that endpoint -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
namespace Slabs
variable {a : Slabs Ξ}
variable {I : Type*} {m : Mesh I a.Domain} {active : a.Domain → Prop}
  {D K : ℝ} {ξ : Ξ} {z y : Y} {b : a.Region} {s h : ℝ}
variable {U : Type*} [NormedAddCommGroup U] {F : a.Domain → U}

def row (a : Slabs Ξ) (K D C : ℝ) (ξ : Ξ) (b : a.Region) :=
  (C * price (a.enlarge K) a.power) * (a.budget D ξ * b.weight)

theorem row_nn (a : Slabs Ξ) (b : a.Region) (p : 0 ≤ D) (u : 1 ≤ K)
    {C : ℝ} (c : 0 ≤ C) (ξ : Ξ) : 0 ≤ a.row K D C ξ b :=
  mul_nonneg (mul_nonneg c (zero_le_one.trans (price_one (a.widen_one u) a.power_pos.le)))
    (mul_nonneg (a.budget_nn p ξ) b.range.1)

theorem Coverage.endpoint (g : a.Coverage m active K) (p : 0 ≤ D)
    (support : Supported active F) (e : m.Bound (Mesh.outer D a.α a.β) F)
    (ξ : Ξ) (x : z ∈ b.domain) (v : y ∈ b.domain) (hp : 0 < h) (t : Near z y h) :
    ‖F (a.point ξ z)‖ ≤ a.row K D (H.cost e) ξ b ∧
      (‖F (a.point ξ z)‖ ≤ a.row K D (H.cost e) ξ b * (h/b.radius)^a.α ∨
       ‖F (a.point ξ y) - F (a.point ξ z)‖ ≤ a.row K D (H.cost e) ξ b * (h/b.radius)^a.α) := by
  have u := g.one
  have R := b.radius_pos
  have d := a.row_nn b p u (H.pos e).le ξ
  by_cases active_at : active (a.point ξ z)
  case neg =>
    rw [support _ active_at,norm_zero]
    exact ⟨d,Or.inl (mul_nonneg d (by positivity))⟩
  obtain ⟨s,j⟩ := g.cover ξ z (Region.slab x) active_at
  obtain ⟨sR,rwgt⟩ := j.band u x
  have pos := mul_nonneg (H.pos e).le (a.budget_nn p ξ)
  have change : a.row K D (H.cost e) ξ b = H.cost e * a.budget D ξ *
      (price (a.enlarge K) a.power * b.radius^a.power) := by
    rw [row,rwgt]
    ring
  rw [change, mul_assoc (H.cost e * a.budget D ξ)]
  refine ⟨(j.value p e).trans (mul_le_mul_of_nonneg_left
    (shell_le (a.widen_one u) a.power_pos.le j.pos R sR) pos),?_⟩
  by_cases small : K*h < s
  · right
    exact (j.diff p u e (Region.slab v) hp t small).trans (mul_le_mul_of_nonneg_left
      (increment_le (a.widen_one u) a.exponents.pos.le a.weight_order j.pos R hp sR) pos)
  left
  exact (j.value p e).trans (mul_le_mul_of_nonneg_left
    (distant_le (a.widen_one u) a.exponents.pos.le a.exponents.alpha.lt.le a.weight_order
      j.pos R hp sR ((le_of_not_gt small).trans (mul_le_mul_of_nonneg_right (a.widen u) hp.le))) pos)

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
