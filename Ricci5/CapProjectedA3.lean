import Ricci5.CapUniformEstimate
import Ricci5.CapDyadicForcing
import Ricci5.ProjectedDirichlet

/-! Conditional a priori part of A3. No uniform bound for the
multiplier is assumed. The coefficients, tests, and rescaled profile on
each box can vary freely within the stated shell and Gram bounds. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.CapHeat.StripNorms
open Ricci5.CapMoments Ricci5.PeriodMoments
variable {D : ℕ → Type*} {P : ∀ n, D n → Type*} (a : StripNorms D P)

/-- Local descriptions of the multiplier after division by A/a². -/
structure ProjectedBoxes (e : DyadicError) (α C K L : ℝ) where
  index : ∀ n, D n → Type
  domain : ∀ n d, index n d → Set AxialPoint
  field : ∀ n d, index n d → AxialPoint → Coeff
  controls : ∀ n d B, 0≤B → (∀ i, BoxBound (domain n d i) α (field n d i) B) → a.Λ n d≤B
  moment : ∀ n d i, MomentBox (domain n d i) α C K L (a.X n d) (a.Y n d) e n (field n d i)

variable {e : DyadicError} {α C K L S : ℝ}
theorem scaled_multiplier (hC : 0≤C) (hK : 0≤K) (hL : 0≤L)
    (boxes : a.ProjectedBoxes e α C K L) :
    a.MultiplierBound (projectionConstant e C K L) e.error := by
  intro n d
  apply boxes.controls
  · exact mul_nonneg (projectionConstant_nonneg e hC hK hL)
      (add_nonneg (a.data_nn _ _) (mul_nonneg (e.error_nn n) (a.section_nn _ _)))
  · intro i
    exact (boxes.moment n d i).estimate hC hK hL (a.section_nn n d)

/-- Includes the multiplier. A Schauder bound, model convergence and
shell-wise estimates are still required for the family under study. -/
theorem uniform_cap_estimate (hS : 0<S) (hC : 0≤C) (hK : 0≤K) (hL : 0≤L)
    (sch : a.LocalSchauder S) (boxes : a.ProjectedBoxes e α C K L)
    (comp : a.ModelCompactness) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N, ∀ d, a.X n d+a.Λ n d≤B*a.Y n d :=
  a.uniform_projected_estimate hS (projectionConstant_nonneg e hC hK hL)
    e.error_nn e.small sch (a.scaled_multiplier hC hK hL boxes) comp

end Ricci5.Kummer.CapHeat.StripNorms
