import Ricci5.KummerB4SourceSum
import Ricci5.KummerB4Stability

/-! # Quantitative hypotheses for the regular source without prescribed inverses -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


namespace RegularGrid
variable {g : RegularGrid J V I K} {h v : J → Jet V} {k : J → ℝ} {c : ℝ}
    {f : Form V} {b : Sharp V}

def inv (f : Form V) (h : J → Jet V) (j : J) := (f+(h j).val).inverse

structure Inputs (g : RegularGrid J V I K) (h v : J → Jet V) (k : J → ℝ) : Prop where
  ray0 : ∀ j x, g.ray j x 0 = j
  spatial : ∀ j x t, k (g.ray j x t) = k j
  cover : Function.Surjective g.shell
  derivative : ∀ x, ∃ D : J → Jet V, (∀ j, HasDerivAt (h ∘ g.ray j x) (D j) 0) ∧
    H g.zero g.ε (D ∘ g.point)
  higher : H g.first g.ε (h ∘ g.point)
  field : H g.zero g.ε (h ∘ g.point)
  scaled : H g.scaled g.δ (h ∘ g.shell)
  lapse : H g.first g.ε (fun i => k (g.point i)-1)
  low : H g.zero g.ε (fun i => k (g.point i)-1)
  shellLapse : H g.scaled g.δ (fun i => k (g.shell i)-1)
  tail : H g.scaled (g.ρ^2*(g.δ*g.t)) (fun i => (v (g.shell i)-h (g.shell i)).dilate (g.ρ i.1))

namespace Inputs
variable (e : g.Inputs h v k)
include e

theorem full : H g.scaled g.δ (v ∘ g.shell) := by
  have a := H.scaled_jet (h:=fun i => v (g.shell i)-h (g.shell i)) g.narrow g.pos e.tail
  exact ((a.mono (u:=g.δ) fun i => mul_le_of_le_one_right (g.smallShell.nonneg i)
    (g.weight.le i)).add e.scaled).congr fun _ => sub_add_cancel _ _

def threshold (c : ℝ) := c/2/(e.scaled.fst.cost+e.full.fst.cost)

theorem threshold_pos (p : 0 < c) : 0 < e.threshold c :=
  div_pos (half_pos p) (add_pos e.scaled.fst.pos e.full.fst.pos)

theorem size (t : ∀ i, g.δ i ≤ e.threshold c) (j : J) :
    ‖(h j).val‖ ≤ c/2 ∧ ‖(v j).val‖ ≤ c/2 := by
  obtain ⟨i,rfl⟩ := e.cover j
  have x := (le_div_iff₀ (add_pos e.scaled.fst.pos e.full.fst.pos)).mp (t i.1)
  have y := g.smallShell.nonneg i.1
  rw [mul_comm] at x
  exact ⟨(e.scaled.fst.val i).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right e.full.fst.pos.le) y).trans x),
    (e.full.fst.val i).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left e.scaled.fst.pos.le) y).trans x)⟩
end Inputs
end RegularGrid

end Ricci5.Kummer.Residual
