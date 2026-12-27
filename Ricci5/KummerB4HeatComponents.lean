import Ricci5.KummerB4HeatDeckPush
import Ricci5.KummerB4HeatRicciSymmetry
import Ricci5.KummerB4HeatFive

/-! # Uniform solutions for all tensor components with the geometric reflection signs -/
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

def ComponentSolutions (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) (w : Ξ → ℝ) (F : a.Domain → Form V) :=
  ∃ B C A : ℝ, 0 < B ∧ a.T ≤ B^2 ∧ 0 < C ∧ 0 < A ∧ ∀ τ ξ i j,
      HeatSplit a.L τ (τ+a.T) B a.α (a.α+a.β) C (A*a.square ξ)
        (A*(a.square ξ + w ξ)) (signPair i j) (clock (-τ)
          (a.component (channel (φ.symm (e i)) (φ.symm (e j))) F ξ))

theorem Solutions.components {w : Ξ → ℝ} (h : a.Solutions w F) (r : a.Invariant φ F)
    (n : ∀ i, ‖φ.symm (e i)‖ ≤ 1) : a.ComponentSolutions φ w F := by
  obtain ⟨B,C,A,b,t,c,p,g⟩ := h
  exact ⟨B,C,A,b,t,c,p,fun τ ξ i j =>
    g τ ξ _ _ (channel_le (n i) (n j)) (r.components ξ i j)⟩

theorem Solutions.five_coordinates {w : Ξ → ℝ} {W : a.Domain → Form (Space Four)}
    (h : a.Solutions w W) (r : a.Invariant five W) :
    a.ComponentSolutions five w W :=
  h.components r five_unit

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
