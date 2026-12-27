import Ricci5.KummerFrechetComp
import Ricci5.KummerFrechetSmul
import Ricci5.KummerMassUniform

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transfer the two operator families through a nonlinear change of
parameters followed by scalar multiplication. This controls the full
multilinear norm, without choosing directions for successive derivatives. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def massTransferCost (D G M : ℕ → ℝ) (n : ℕ) : ℝ :=
  |frechetSmulCost G (frechetCompCost D M) n| + 1

theorem massTransferCost_pos (D G M : ℕ → ℝ) (n : ℕ) : 0 < massTransferCost D G M n :=
  by unfold massTransferCost; positivity

theorem mass_transfer {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : (Tip → ℝ) → ℝ} {s : (Tip → ℝ) → (Tip → ℝ)}
    {A : (Tip → ℝ) → F} {D G M : ℕ → ℝ} {u : Tip → ℝ}
    (hs : MassJetBound s u D) (ha : MassJetBound a u G)
    (hA : MassJetBound A (s u) M) :
    MassJetBound (fun v => a v • A (s v)) u (massTransferCost D G M) := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (A ∘ s) u := hA.1.comp u hs.1
  refine ⟨ha.1.smul h,fun n => ?_⟩
  exact (frechet_smul_bound ha.1 h ha.2
    (frechet_comp_bound hs.1 hA.1 hs.2 hA.2) n).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Ricci5.Kummer.RealGeometry
