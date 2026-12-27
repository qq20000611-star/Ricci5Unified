import Ricci5.KummerB4HeatSum

/-! # Application of A2 with one constant before all components, paths and time origins -/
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
variable {Q R : a.Domain → Form V} {w : Ξ → ℝ}

def Symmetry (a : Slabs Ξ) (c : Parity) (F : Field) :=
  ∀ z ∈ slab a.T, F (z.1,reflect z.2) = c.val * F z

theorem solve {Z : Field} {c : Parity} {B C N M : ℝ} (k : a.L.Stable)
    (d : 0 < B) (j : a.T ≤ B^2) (cost : Prices a.L.radius a.collar B a.α (a.α+a.β) C)
    (p : Lift a.L a.T c Z) (h : SumSpace a.L a.collar a.T a.α (a.α+a.β) N M Z)
    (τ : ℝ) : HeatSplit a.L τ (τ+a.T) B a.α (a.α+a.β) C N M c (clock (-τ) Z) := by
  obtain ⟨F,H,G,r,t,u,v,e⟩ := h.characters k p
  have q := assemble d j cost r t u v
  have elapsed : τ + a.T - τ = a.T := by ring
  rw [←elapsed,←clock_right τ F,←clock_right τ H] at q
  exact q.actual.combine (by simpa only [clock_right,elapsed] using! e)

def Solutions (a : Slabs Ξ) (w : Ξ → ℝ) (F : a.Domain → Form V) :=
  ∃ B C A : ℝ, 0 < B ∧ a.T ≤ B^2 ∧ 0 < C ∧ 0 < A ∧
    ∀ (τ : ℝ) (ξ : Ξ) (l : Form V →L[ℝ] ℝ) (c : Parity), ‖l‖ ≤ 1 →
      a.Symmetry c (a.component l F ξ) →
      HeatSplit a.L τ (τ+a.T) B a.α (a.α+a.β) C (A*a.square ξ)
        (A*(a.square ξ + w ξ)) c (clock (-τ) (a.component l F ξ))

theorem Source.solutions (f : a.Source w Q) (k : a.L.Stable) : a.Solutions w Q := by
  let B := a.T + 1
  have d : 0 < B := by unfold B; linarith [a.duration]
  have j : a.T ≤ B^2 := by unfold B; nlinarith [sq_nonneg a.T]
  have cost := prices a.L.radius a.collar d a.exponents
  obtain ⟨A,p,t⟩ := f
  refine ⟨B,_,A,d,j,cost.pos,p,?_⟩
  intro τ ξ l c u h
  exact solve k d j cost ⟨a.component_period l Q ξ,h⟩ (t ξ l u) τ

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
