import Ricci5.KummerB4HeatStandard
import Ricci5.KummerB4HeatTheorem
import Ricci5.KummerA2Kummer

/-! # The twenty-five heat problems on the original torus with all sixteen axes -/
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

open ProductLattice

variable {L : Submodule ℤ Four} [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ}
  {w : Ξ → ℝ} {F : a.Domain → Form (Space Four)}

def MarkedSolutions (a : Slabs Ξ) (L : Submodule ℤ Four) [DiscreteTopology L]
    [IsZLattice ℝ L] (p : 0 < r) (w : Ξ → ℝ) (F : a.Domain → Form (Space Four)) :=
  ∃ B C A : ℝ, 0 < B ∧ a.T ≤ B^2 ∧ 0 < C ∧ 0 < A ∧ ∀ τ ξ i j,
    MarkedHeat L p τ (τ+a.T) B a.α (a.α+a.β) C (A*a.square ξ)
      (A*(a.square ξ + w ξ)) (signPair i j) (clock (-τ)
        (a.component (channel (five.symm (e i)) (five.symm (e j))) F ξ))

theorem ComponentSolutions.marked {p : 0 < r} (u : a.ComponentSolutions five w F)
    (m : a.L = simultaneous L p) : a.MarkedSolutions L p w F := by
  obtain ⟨B,C,A,b,t,c,j,h⟩ := u
  refine ⟨B,C,A,b,t,c,j,?_⟩
  intro τ ξ i k
  have g := h τ ξ i k
  rw [m] at g
  exact g.marked

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
