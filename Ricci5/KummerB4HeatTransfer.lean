import Ricci5.KummerB4HeatEndpoint
import Ricci5.KummerB4HeatTail

/-! # Tail transfer with only active diagonal and near-pair tests -/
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
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}

theorem Coverage.pair (g : a.Coverage m active K) (p : 0 ≤ D)
    (support : Supported active F) (e : m.Bound (Mesh.outer D a.α a.β) F)
    (ξ : Ξ) (i : Sample b.domain) :
    ‖F (a.point ξ i.y) - F (a.point ξ i.z)‖ ≤
      (2 * a.row K D (H.cost e) ξ b) * (i.h/b.radius)^a.α := by
  have f := g.endpoint p support e ξ i.l i.r i.pos i.near
  have r := g.endpoint p support e ξ i.r i.l i.pos i.near.symm
  rw [norm_sub_rev] at r
  rw [mul_assoc]
  have pos := mul_nonneg (a.row_nn b p g.one (H.pos e).le ξ)
    (Real.rpow_nonneg (div_pos i.pos b.radius_pos).le a.α)
  rcases f.2 with j|j
  · rcases r.2 with k|k
    · exact (norm_sub_le _ _).trans ((add_le_add k j).trans_eq (two_mul _).symm)
    exact k.trans (by linarith)
  exact j.trans (by linarith)

theorem Coverage.regions (g : a.Coverage m active K) (p : 0 ≤ D)
    (support : Supported active F) (e : m.Bound (Mesh.outer D a.α a.β) F)
    (φ : V ≃ₗ[ℝ] E) : a.Regions φ (a.budget D) F := by
  let C := H.cost e * price (a.enlarge K) a.power
  have c : 1 ≤ C := one_le_mul_of_one_le_of_one_le (H.one e)
    (price_one (a.widen_one g.one) a.power_pos.le)
  refine ⟨2*C,by linarith,?_,?_⟩
  · rintro ⟨⟨ξ,b,i⟩,l⟩
    change ‖F (a.point ξ (i.endpoint l))‖ ≤ 2*C * (a.budget D ξ*b.weight)
    have u := i.mem l
    have q := g.endpoint p support e ξ u u one_pos (Near.refl _ zero_le_one)
    rw [mul_assoc]
    exact q.1.trans (le_mul_of_one_le_left (a.row_nn b p g.one (H.pos e).le ξ) (by norm_num))
  rintro ⟨ξ,b,i⟩
  change ‖F (a.point ξ i.y) - F (a.point ξ i.z)‖ ≤
    2*C*(a.budget D ξ*b.weight)*(i.h/b.radius)^a.α
  rw [mul_assoc (2:ℝ) C]
  exact g.pair p support e ξ i

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
