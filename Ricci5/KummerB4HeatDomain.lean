import Ricci5.KummerA2CoverStability
import Ricci5.KummerB4RegularNorm

/-! # Periodic material domains for families of regular sources -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}

/-- A single family index can encode all data with common constants.
    Time is elapsed time. The spatial domain is the full flat cover
    before transverse inversion. -/
structure Slabs (Ξ : Type*) where
  L : Cover
  collar : Collar
  narrow : collar.δ₀ ≤ 1
  T : ℝ
  duration : 0 ≤ T
  α : ℝ
  β : ℝ
  exponents : Gap α (α+β)
  ε : Ξ → ℝ
  small : Small ε

namespace Slabs
variable (a : Slabs Ξ)

abbrev Domain := Ξ × Icc (0:ℝ) a.T × (E ⧸ a.L.Λ)
def point (ξ : Ξ) (z : Y) : a.Domain :=
  (ξ,projIcc 0 a.T a.duration z.1, QuotientAddGroup.mk z.2)

theorem point_period {v : E} (h : v ∈ a.L.Λ) (ξ : Ξ) (z : Y) :
    a.point ξ (z.1,z.2+v) = a.point ξ z := by
  simp only [point,QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff v).mpr h,add_zero]

theorem covered (j : a.Domain) : ∃ ξ z, z ∈ slab a.T ∧ a.point ξ z = j := by
  rcases j with ⟨ξ,t,x⟩
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨ξ,(t.val,y),t.property,by simp only [point,projIcc_of_mem a.duration t.property]⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def ray (φ : V ≃ₗ[ℝ] E) (j : a.Domain) (x : V) (r : ℝ) : a.Domain :=
  (j.1,j.2.1,j.2.2 + QuotientAddGroup.mk (r • φ x))

theorem ray_zero (φ : V ≃ₗ[ℝ] E) (j : a.Domain) (x : V) : a.ray φ j x 0 = j := by
  simp [ray]

theorem ray_basis (φ : V ≃ₗ[ℝ] E) (ξ : Ξ) (t : ℝ) (x : E) (i : Ix) (s : ℝ) :
    a.ray φ (a.point ξ (t,x)) (φ.symm (e i)) s = a.point ξ (t,x+s • e i) := by
  simp only [ray,point,QuotientAddGroup.mk_add,LinearEquiv.apply_symm_apply]

def read {U : Type*} (f : a.Domain → U) (ξ : Ξ) := fun z => f (a.point ξ z)

theorem periodic (f : a.Domain → ℝ) (ξ : Ξ) :
    Periodic a.L a.T (a.read f ξ) := by
  intro v hv z _
  exact congrArg f (a.point_period hv ξ z)

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
