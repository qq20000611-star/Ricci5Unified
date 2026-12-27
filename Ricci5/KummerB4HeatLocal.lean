import Ricci5.KummerB4HeatCoverage

/-! # From a B4 mesh estimate to short-pair estimates at the physical scale -/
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

theorem at_scale {i : I} (p : 0 ≤ D) (v : (m.p i).ε ≤ a.ε ξ) (e : (m.p i).s = s) :
    Mesh.outer D a.α a.β (m.p i) ≤ a.budget D ξ * s^a.power := by
  rw [Mesh.outer,Scale.tail,e,add_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl v) p)
    (Real.rpow_nonneg ((m.p i).s0.le.trans_eq e) _)

theorem Samples.value (r : a.Samples m K ξ z s) (p : 0 ≤ D)
    (g : m.Bound (Mesh.outer D a.α a.β) F) :
    ‖F (a.point ξ z)‖ ≤ H.cost g * a.budget D ξ * s^a.power := by
  obtain ⟨i,h,e,v⟩ := r.diag
  rw [← h,mul_assoc]
  exact (H.val g (i,false)).trans (mul_le_mul_of_nonneg_left (at_scale p v e) (H.pos g).le)

theorem Samples.diff (r : a.Samples m K ξ z s) (p : 0 ≤ D) (u : 1 ≤ K)
    (g : m.Bound (Mesh.outer D a.α a.β) F)
    (q : y ∈ slab a.T) (hp : 0 < h) (t : Near z y h) (small : K*h < s) :
    ‖F (a.point ξ y) - F (a.point ξ z)‖ ≤
      H.cost g * a.budget D ξ * (s^a.power * (a.enlarge K * (h/s)^a.α)) := by
  obtain ⟨i,hz,hy,e,v,l⟩ := r.pairs y q h hp t small
  rw [←hy,←hz,← mul_assoc (H.cost g * a.budget D ξ),mul_assoc (H.cost g) (a.budget D ξ)]
  have l' := l.trans (mul_le_mul_of_nonneg_right (a.widen u)
    (Real.rpow_nonneg (div_pos hp r.pos).le _))
  exact (H.diff g i).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (at_scale p v e) (H.pos g).le) l' (m.d.nonneg i) (mul_nonneg (H.pos g).le
      (mul_nonneg (a.budget_nn p _) (Real.rpow_nonneg r.pos.le _))))

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
