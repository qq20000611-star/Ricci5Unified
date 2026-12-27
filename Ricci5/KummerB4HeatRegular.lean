import Ricci5.KummerB4HeatRead

/-! # Regular C¹⁺α data from spatial rays and the two unscaled tests -/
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
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : a.Domain → U} {l : U →L[ℝ] ℝ} {w : Ξ → ℝ}

theorem component_deriv {D : a.Domain → U} (l : U →L[ℝ] ℝ)
    (ξ : Ξ) (i : Ix) (h : ∀ j,
      HasDerivAt (F ∘ (a.grid φ).ray j (φ.symm (e i))) (D j) 0)
    (t : ℝ) : Spatial i (a.component l F ξ) (a.component l D ξ) t := by
  intro x
  have q := l.hasFDerivAt.comp_hasDerivAt 0 (h (a.point ξ (t,x)))
  simpa only [component,read,Function.comp_def,grid,ray_basis] using! q

theorem regular_input (h : H (a.grid φ).first ((a.grid φ).ε^2) (F ∘ (a.grid φ).point))
    (d : ∀ x, ∃ D : a.Domain → U,
      (∀ j, HasDerivAt (F ∘ (a.grid φ).ray j x) (D j) 0) ∧
      H (a.grid φ).zero ((a.grid φ).ε^2) (D ∘ (a.grid φ).point)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Ξ) (l : U →L[ℝ] ℝ), ‖l‖ ≤ 1 →
      ∃ G : Ix → Field, Regular a.T a.α (C*a.ε ξ^2) (a.component l F ξ) G := by
  choose D eq bd using fun i => d (φ.symm (e i))
  obtain ⟨B,hB⟩ := Finite.exists_le (fun i => (bd i).cost)
  let C := max h.cost B
  have pos := h.pos.trans_le (le_max_left h.cost B)
  refine ⟨C,pos,?_⟩
  intro ξ l u
  have f := first_test h u ξ
  have g (i) := zero_test (bd i) u ξ
  have le := mul_le_mul_of_nonneg_right (le_max_left h.cost B) (sq_nonneg (a.ε ξ))
  have p (i) := mul_le_mul_of_nonneg_right ((hB i).trans (le_max_right h.cost B))
    (sq_nonneg (a.ε ξ))
  exact ⟨fun i => a.component l (D i) ξ,
    a.exponents.alpha,mul_nonneg pos.le (sq_nonneg _),
    fun i t _ => component_deriv l ξ i (eq i) t,
    f.bdd.mono le,f.tick.mono le,fun i => (g i).bdd.mono (p i),fun i => (g i).osc.mono (p i)⟩

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
