import Ricci5.KummerB4TailSource
import Ricci5.KummerB4SourceDerivative

/-! # The parabolic sum norm in fixed chart components -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


/-- The domain J includes the parameters and time of the chart.
    The argument of a coordinate ray is physical displacement. -/
structure RegularGrid (J V I K : Type*) where
  ray : J → V → ℝ → J
  point : Points I → J
  shell : Points K → J
  first : Grid I
  zero : Grid I
  scaled : Grid K
  ε : I → ℝ
  δ : K → ℝ
  ρ : K → ℝ
  t : K → ℝ
  small : Small ε
  smallShell : Small δ
  pos : ∀ i, 0 < ρ i
  narrow : Small ρ
  weight : Small t

namespace RegularGrid
variable (g : RegularGrid J V I K)
def One (w : I → ℝ) (F : J → ℝ) :=
  H g.first w (F ∘ g.point) ∧ ∀ x : V, ∃ D : J → ℝ,
    (∀ j, HasDerivAt (F ∘ g.ray j x) (D j) 0) ∧ H g.zero w (D ∘ g.point)

def SumBound (F : J → ℝ) :=
  ∃ A : J → ℝ, g.One (g.ε^2) A ∧ H g.scaled (g.δ^2*g.t) ((F-A) ∘ g.shell)

structure Path (h : J → Jet V) (k : J → ℝ) (r : J → Sharp V) (f : Form V) : Prop where
  ray0 : ∀ j x, g.ray j x 0 = j
  spatial : ∀ j x t, k (g.ray j x t) = k j
  dual : ∀ j, DualAt (f+(h j).val) (r j)
  derivative : ∀ x, ∃ D : J → Jet V, (∀ j, HasDerivAt (h ∘ g.ray j x) (D j) 0) ∧
    H g.zero g.ε (D ∘ g.point)

structure Bounds (h : J → Jet V) (k : J → ℝ) (r : J → Sharp V) (d : Grid I) : Prop where
  lapse : H d 1 (k ∘ g.point)
  close : H d g.ε (fun i => k (g.point i) - 1)
  field : H d g.ε (h ∘ g.point)
  inverse : H d 1 (r ∘ g.point)

structure Tail (h v : J → Jet V) (k : J → ℝ) (r s : J → Sharp V) (f : Form V) : Prop where
  dual : ∀ j, DualAt (f+(v j).val) (s j)
  lapse : H g.scaled 1 (k ∘ g.shell)
  close : H g.scaled g.δ (fun i => k (g.shell i) - 1)
  field : H g.scaled g.δ (h ∘ g.shell)
  inverse : H g.scaled 1 (r ∘ g.shell)
  full : H g.scaled 1 (s ∘ g.shell)
  tail : H g.scaled (g.ρ^2*(g.δ*g.t))
    (fun i => (v (g.shell i)-h (g.shell i)).dilate (g.ρ i.1))
end RegularGrid

end Ricci5.Kummer.Residual
