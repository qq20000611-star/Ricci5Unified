import Ricci5.KummerB4HeatDeck

/-! # Invariance of the pushed exterior error without choosing a global inverse -/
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

namespace Deck
variable {r : a.Deck T}

theorem descend (e : Supported T.image S) (h : r.Tensor φ (T.lift S)) :
    a.Invariant φ S := by
  intro ξ q x y
  by_cases t : T.image (a.point ξ q)
  case neg =>
    rw [e _ t,e _ (mt (r.image_iff ξ q).mp t)]
    simp
  obtain ⟨i,hi,k⟩ := t
  obtain ⟨v,rfl⟩ := (r.Jφ i).surjective x
  obtain ⟨w,rfl⟩ := (r.Jφ i).surjective y
  have g := h i hi v w
  rw [Transfer.lift,Transfer.lift,r.pull i hi,r.pull _ (r.other_shell i hi),
    r.image i hi ξ q k,k,r.commute,r.commute] at g
  exact g

theorem Tensor.shell (f : r.Tensor φ R) (g : r.Tensor φ P) (u : a.Invariant φ S) :
    r.Tensor φ (T.shellError R S P) := by
  intro i hi x y
  simp only [Transfer.shellError,Transfer.remainder,smul_apply,sub_apply,
    r.zone i hi,f i hi x y,g i hi x y,r.lift u i hi x y]

theorem error (f : r.Tensor φ R) (g : r.Tensor φ P) (u : a.Invariant φ S)
    (e : ∀ i, (z i).Far → R i = T.lift S i) :
    a.Invariant φ (T.exteriorError R S P) := by
  apply descend (r:=r) (T.support _)
  rw [T.cancellation (T.shell_support R S P e)]
  exact f.shell g u

end Deck

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
