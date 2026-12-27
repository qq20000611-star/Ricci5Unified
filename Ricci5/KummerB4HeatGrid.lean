import Ricci5.KummerB4HeatSample

/-! # A canonical choice of the B4 regular grid on the full periodic slab -/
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
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}

abbrev Full (a : Slabs Ξ) := Ξ × Sample (slab a.T)
abbrev Shell (a : Slabs Ξ) := Ξ × (Σ b : Region a, Sample b.domain)

def atFull (a : Slabs Ξ) (i : Points a.Full) :=
  a.point i.1.1 (i.1.2.endpoint i.2)
def atShell (a : Slabs Ξ) (i : Points a.Shell) :=
  a.point i.1.1 (i.1.2.2.endpoint i.2)

def grid (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) : RegularGrid a.Domain V a.Full a.Shell where
  ray := a.ray φ
  point := a.atFull
  shell := a.atShell
  first := ⟨fun i => i.2.firstGap a.α, fun i => i.2.gap_nn _⟩
  zero := ⟨fun i => i.2.h^a.α,fun i => Real.rpow_nonneg i.2.pos.le _⟩
  scaled := ⟨fun i => (i.2.2.h/i.2.1.radius)^a.α,
    fun i => Real.rpow_nonneg (div_pos i.2.2.pos i.2.1.radius_pos).le _⟩
  ε i := a.ε i.1
  δ i := a.ε i.1
  ρ i := i.2.1.radius
  t i := i.2.1.weight
  small := ⟨fun _ => a.small.nonneg _,fun _ => a.small.le _⟩
  smallShell := ⟨fun _ => a.small.nonneg _,fun _ => a.small.le _⟩
  pos i := i.2.1.radius_pos
  narrow := ⟨fun i => i.2.1.radius_pos.le,fun i => i.2.1.radius_le⟩
  weight := ⟨fun i => i.2.1.range.1,fun i => i.2.1.range.2⟩

theorem region_exists (a : Slabs Ξ) (z : Y) (h : z ∈ slab a.T) :
    ∃ b : Region a, z ∈ b.domain := by
  rcases (a.L.radius.nn z.2).eq_or_lt with e|p
  · exact ⟨.axis,h,e.symm⟩
  by_cases t : a.L.radius.ρ z.2 ≤ a.collar.δ₀
  · exact ⟨.tip z h p t,h,Near.refl z (mul_pos a.collar.width p).le⟩
  exact ⟨.away,h,(half_le_self a.collar.outer.le).trans (le_of_not_ge t)⟩

theorem cover (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) : Function.Surjective (a.grid φ).shell := by
  intro j
  obtain ⟨ξ,z,h,rfl⟩ := a.covered j
  obtain ⟨b,hb⟩ := a.region_exists z h
  exact ⟨((ξ,⟨b,Sample.diag z hb⟩),true),rfl⟩

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
