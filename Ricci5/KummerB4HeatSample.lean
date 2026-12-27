import Ricci5.KummerB4HeatDomain

/-! # All Hölder pairs, including equal points, time pairs, and the three regions -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}

structure Sample (D : Set Y) where
  z : Y
  y : Y
  l : z ∈ D
  r : y ∈ D
  h : ℝ
  pos : 0 < h
  near : Near z y h

namespace Sample
variable {D : Set Y}
def diag (z : Y) (e : z ∈ D) : Sample D := ⟨z,z,e,e,1,one_pos,Near.refl _ zero_le_one⟩
def endpoint (i : Sample D) (b : Bool) : Y := if b then i.y else i.z

theorem mem (i : Sample D) (b : Bool) : i.endpoint b ∈ D := by
  cases b
  · exact i.l
  exact i.r

def firstGap (i : Sample D) (α : ℝ) :=
  if i.y.2 = i.z.2 then i.h^(1+α) else i.h+i.h^(1+α)

theorem gap_nn (i : Sample D) (α : ℝ) : 0 ≤ i.firstGap α := by
  have := i.pos
  unfold firstGap
  split <;> positivity
end Sample

namespace Slabs
variable (a : Slabs Ξ)

inductive Region (a : Slabs Ξ) where
  | axis
  | tip (z : Y) (hz : z ∈ slab a.T) (p : 0 < a.L.radius.ρ z.2)
      (t : a.L.radius.ρ z.2 ≤ a.collar.δ₀)
  | away

namespace Region
variable {a}
def domain : Region a → Set Y
  | .axis => {z ∈ slab a.T | a.L.radius.ρ z.2 = 0}
  | .tip z _ _ _ => box a.T z (a.collar.κ*a.L.radius.ρ z.2)
  | .away => exterior a.L.radius a.collar a.T

def radius : Region a → ℝ
  | .tip z _ _ _ => a.L.radius.ρ z.2
  | _ => 1

def weight : Region a → ℝ
  | .axis => 0
  | .tip z _ _ _ => a.L.radius.ρ z.2 ^ (1+(a.α+a.β))
  | .away => 1

theorem radius_pos (b : Region a) : 0 < b.radius := by
  cases b with
  | tip z h p _ => exact p
  | _ => exact one_pos

theorem radius_le (b : Region a) : b.radius ≤ 1 := by
  cases b with
  | tip z h p t => exact t.trans a.narrow
  | _ => exact le_rfl

theorem range (b : Region a) : b.weight ∈ Icc (0:ℝ) 1 := by
  cases b with
  | tip z h p t =>
    exact ⟨Real.rpow_nonneg p.le _,Real.rpow_le_one p.le (t.trans a.narrow)
      (by linarith [a.exponents.pos,a.exponents.gap] : 0 ≤ 1+(a.α+a.β))⟩
  | axis => exact left_mem_Icc.mpr zero_le_one
  | away => exact right_mem_Icc.mpr zero_le_one

end Region
end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
