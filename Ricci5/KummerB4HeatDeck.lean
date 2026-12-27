import Ricci5.KummerB4HeatEquivariance
import Ricci5.KummerB4ShellSupport

/-! # Lifted inversion on a regular shell and the two resolved tensors -/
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
variable [FiniteDimensional ℝ V] {J : Type*} {z : J → Zone}
    {T : Transfer z a.Domain (Form V) (Form V)}
    {R P : J → Form V} {S : a.Domain → Form V}

/-- On the shell the lift is the full pullback by the Fermi map.
    The local representative of the other lift has the same radius,
    reference scale and cutoffs. No inverse outside this shell is used. -/
structure Deck (a : Slabs Ξ) (T : Transfer z a.Domain (Form V) (Form V)) where
  other : J → J
  Jφ : J → V ≃L[ℝ] V
  zone : ∀ i, (z i).Shell → z (other i) = z i
  image : ∀ i, (z i).Shell → ∀ ξ y, T.Φ i = a.point ξ y →
    T.Φ (other i) = a.point ξ (mirror y)
  pull : ∀ i, (z i).Shell → ∀ (f : Form V) x y, T.map i f x y = f (Jφ i x) (Jφ i y)

namespace Deck
variable (r : a.Deck T)

/-- Differential of the change between the two lifted charts. -/
def transition (φ : V ≃ₗ[ℝ] E) (i : J) :=
  ((r.Jφ i).trans (flip φ)).trans (r.Jφ (r.other i)).symm

theorem commute (φ : V ≃ₗ[ℝ] E) (i : J) (x : V) :
    r.Jφ (r.other i) (r.transition φ i x) = flip φ (r.Jφ i x) :=
  (r.Jφ (r.other i)).apply_symm_apply _

def Tensor (φ : V ≃ₗ[ℝ] E) (R : J → Form V) :=
  ∀ i, (z i).Shell → ∀ x y,
    R (r.other i) (r.transition φ i x) (r.transition φ i y) = R i x y

omit [FiniteDimensional ℝ V] in
theorem other_shell (i : J) (hi : (z i).Shell) : (z (r.other i)).Shell :=
  (r.zone i hi).symm ▸ hi

include r in
omit [FiniteDimensional ℝ V] in
theorem image_iff (ξ : Ξ) (y : Y) : T.image (a.point ξ (mirror y)) ↔ T.image (a.point ξ y) := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨_,r.other_shell i hi,by simpa using r.image i hi ξ (mirror y) h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨_,r.other_shell i hi,r.image i hi ξ y h⟩

theorem lift (p : a.Invariant φ S) : r.Tensor φ (T.lift S) := by
  intro i hi x y
  obtain ⟨ξ,q,_,h⟩ := a.covered (T.Φ i)
  rw [Transfer.lift,Transfer.lift,r.pull i hi,r.pull _ (r.other_shell i hi),
    r.image _ hi _ _ h.symm,←h,r.commute,r.commute,p ξ q]

end Deck

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
