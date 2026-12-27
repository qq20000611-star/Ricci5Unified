import Ricci5.KummerB4HeatTrace

/-! # Action of transverse inversion on the five-dimensional component frame -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}

def channel (x y : V) : Form V →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (Dual V) x)

@[simp] theorem channel_apply (x y : V) (f : Form V) : channel x y f = f x y := rfl

theorem channel_le {x y : V} (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) : ‖channel x y‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul,channel_apply]
  exact ((f x).le_opNorm y).trans ((mul_le_of_le_one_right (norm_nonneg _) v).trans
    ((f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) u)))

variable [FiniteDimensional ℝ V]

def flip (φ : V ≃ₗ[ℝ] E) : V ≃L[ℝ] V :=
  ((φ.trans reflection.toLinearEquiv).trans φ.symm).toContinuousLinearEquiv

@[simp] theorem flip_eq (φ : V ≃ₗ[ℝ] E) (x : V) : φ (flip φ x) = reflect (φ x) :=
  φ.apply_symm_apply _

@[simp] theorem flip_twice (φ : V ≃ₗ[ℝ] E) (x : V) : flip φ (flip φ x) = x := by
  apply φ.injective
  simp

theorem flip_e (φ : V ≃ₗ[ℝ] E) (i : Ix) :
    flip φ (φ.symm (e i)) = reflectSign i • φ.symm (e i) := by
  apply φ.injective
  rw [flip_eq,map_smul,LinearEquiv.apply_symm_apply,reflect_basis]

def signPair (i j : Ix) : Parity :=
  if i = 0 then (if j = 0 then .even else .odd)
  else (if j = 0 then .odd else .even)

theorem signPair_val (i j : Ix) : (signPair i j).val = reflectSign i * reflectSign j := by
  unfold signPair reflectSign
  split_ifs <;> simp [Parity.val]

theorem Euclidean.invert {f : Form V} (p : Euclidean φ f) (x y : V) :
    f (flip φ x) (flip φ y) = f x y := by
  rw [p,p,flip_eq,flip_eq]
  exact reflection.inner_map_map _ _

end FlatCylinder

end Ricci5.Kummer.Residual
