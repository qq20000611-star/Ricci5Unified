import Ricci5.KummerB4HeatPowers

/-! # Active regular shell coverage in physical coordinates -/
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

def power (a : Slabs Ξ) := 1+(a.α+a.β)
def enlarge (a : Slabs Ξ) (K : ℝ) := K*(1+a.collar.κ)
def budget (a : Slabs Ξ) (D : ℝ) (ξ : Ξ) := D*(1+a.ε ξ)

theorem weight_order (a : Slabs Ξ) : a.α ≤ a.power := by
  unfold power
  linarith [a.exponents.gap]

theorem power_pos (a : Slabs Ξ) : 0 < a.power := a.exponents.pos.trans_le a.weight_order

theorem widen (a : Slabs Ξ) (p : 1 ≤ K) : K ≤ a.enlarge K :=
  le_mul_of_one_le_right (zero_le_one.trans p) (le_add_of_nonneg_right a.collar.width.le)

theorem widen_one (a : Slabs Ξ) (p : 1 ≤ K) : 1 ≤ a.enlarge K := p.trans (a.widen p)

theorem budget_nn (a : Slabs Ξ) (p : 0 ≤ D) (ξ : Ξ) : 0 ≤ a.budget D ξ :=
  mul_nonneg p (add_nonneg zero_le_one (a.small.nonneg ξ))

/-- Local coverage is geometric. There are no tests outside the active
    set except for the second endpoint of a short pair. -/
structure Samples (a : Slabs Ξ) (m : Mesh I a.Domain) (K : ℝ)
    (ξ : Ξ) (z : Y) (s : ℝ) : Prop where
  pos : 0 < s
  narrow : s ≤ 1
  radial : s ≤ K*a.L.radius.ρ z.2
  diag : ∃ i, m.point (i,false) = a.point ξ z ∧ (m.p i).s = s ∧ (m.p i).ε ≤ a.ε ξ
  pairs : ∀ y ∈ slab a.T, ∀ h, 0 < h → Near z y h → K*h < s →
    ∃ i, m.point (i,false) = a.point ξ z ∧ m.point (i,true) = a.point ξ y ∧
      (m.p i).s = s ∧ (m.p i).ε ≤ a.ε ξ ∧ m.d.gap i ≤ K*(h/s)^a.α

structure Coverage (a : Slabs Ξ) (m : Mesh I a.Domain) (active : a.Domain → Prop)
    (K : ℝ) : Prop where
  one : 1 ≤ K
  cover : ∀ ξ z, z ∈ slab a.T → active (a.point ξ z) → ∃ s, a.Samples m K ξ z s

theorem Region.slab {b : a.Region} {z} (h : z ∈ b.domain) : z ∈ AxisHeat.slab a.T := by
  cases b <;> exact h.1

theorem Samples.band (p : a.Samples m K ξ z s) (u : 1 ≤ K) (q : z ∈ b.domain) :
    s ≤ a.enlarge K * b.radius ∧ b.weight = b.radius ^ a.power := by
  cases b with
  | axis =>
    have h := p.radial
    rw [show a.L.radius.ρ z.2 = 0 from q.2,mul_zero] at h
    exact False.elim (p.pos.not_ge h)
  | away =>
    simp only [Region.radius,Region.weight,mul_one,Real.one_rpow,and_true]
    exact p.narrow.trans (a.widen_one u)
  | tip x hx t l =>
    have e := (a.L.radius.lip x.2 z.2).trans (add_le_add le_rfl q.2.space)
    refine ⟨p.radial.trans ?_,rfl⟩
    refine (mul_le_mul_of_nonneg_left e (zero_le_one.trans u)).trans_eq ?_
    unfold enlarge
    rw [Region.radius]
    ring

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
