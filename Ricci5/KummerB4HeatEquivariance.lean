import Ricci5.KummerB4HeatInversion
import Ricci5.KummerB4HeatSolve

/-! # Inversion on periodic tensors and spatial rays -/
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
variable {v : a.Domain → Jet V} {u : a.Domain → Form V}
variable [FiniteDimensional ℝ V] {ξ : Ξ} {F G : a.Domain → Form V}

def mirror (z : Y) : Y := (z.1,reflect z.2)

@[simp] theorem mirror_twice (z : Y) : mirror (mirror z) = z := by simp [mirror]

def Invariant (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) (F : a.Domain → Form V) :=
  ∀ ξ z x y, F (a.point ξ (mirror z)) (flip φ x) (flip φ y) = F (a.point ξ z) x y

theorem Invariant.add (h : a.Invariant φ F) (g : a.Invariant φ G) : a.Invariant φ (F+G) := by
  intro i z x y
  simp only [Pi.add_apply,add_apply,h _ _ _ _,g _ _ _ _]

theorem Invariant.sub (h : a.Invariant φ F) (g : a.Invariant φ G) : a.Invariant φ (F-G) := by
  intro i z x y
  simp only [Pi.sub_apply,sub_apply,h _ _ _ _,g _ _ _ _]

theorem Invariant.components (p : a.Invariant φ F) (ξ : Ξ) (i j : Ix) :
    a.Symmetry (signPair i j)
      (a.component (channel (φ.symm (e i)) (φ.symm (e j))) F ξ) := by
  intro z _
  have k := p ξ (mirror z) (φ.symm (e i)) (φ.symm (e j))
  simp only [mirror_twice,flip_e,map_smul,smul_apply,smul_eq_mul,←mul_assoc,←signPair_val] at k
  rw [signPair_val,mul_comm (reflectSign j),←signPair_val] at k
  exact k.symm

omit [FiniteDimensional ℝ V] in
theorem ray_point (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) (ξ : Ξ) (z : Y) (x : V) (s : ℝ) :
    a.ray φ (a.point ξ z) x s = a.point ξ (z.1,z.2 + s • φ x) := by
  simp only [ray,point,QuotientAddGroup.mk_add]

theorem ray_mirror (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) (ξ : Ξ) (z : Y) (x : V) (s : ℝ) :
    a.ray φ (a.point ξ (mirror z)) (flip φ x) s =
      a.point ξ (mirror (z.1,z.2+s • φ x)) := by
  rw [ray_point,flip_eq]
  have h : reflect (z.2+s • φ x) = reflect z.2 + s • reflect (φ x) := by
    change reflection (z.2+s • φ x) = _
    rw [map_add,map_smul,reflection_apply,reflection_apply]
  simp only [mirror,h]

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
