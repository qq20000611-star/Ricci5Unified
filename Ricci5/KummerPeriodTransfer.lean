import Ricci5.KummerAreaParameter
import Ricci5.KummerCompositeBounds
import Ricci5.KummerScalarProductBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Quantitative pullback of parameter-dependent operators and of
covector-valued one-forms on the relative area line. The latter picks
up the derivative of the area coordinate. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {η ρ : ℝ} {D C : ℕ → ℝ} {f : ℝ → X}

theorem period_comp_bound
    (maps : MapsTo areaCoordinate (ball (0:ℝ) ρ) (ball (1:ℝ) η))
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) areaCoordinate (ball (0:ℝ) ρ))
    (bd : ∀ n u, u ∈ ball (0:ℝ) ρ → ‖iteratedDeriv n areaCoordinate u‖ ≤ D n)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball (1:ℝ) η))
    (bf : ∀ n b, b ∈ ball (1:ℝ) η → ‖iteratedDeriv n f b‖ ≤ C n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ areaCoordinate) (ball (0:ℝ) ρ) ∧
      ∀ n u, u ∈ ball (0:ℝ) ρ →
        ‖iteratedDeriv n (f ∘ areaCoordinate) u‖ ≤ compositeCost C D n := by
  refine ⟨hf.comp hc maps,?_⟩
  intro n u hit
  simpa only [mul_one] using composite_bound (C:=C) isOpen_ball isOpen_ball hc hf maps
    zero_le_one (fun i b hb => (bf i b hb).trans_eq (mul_one _).symm) bd n u hit

theorem period_form_bound {ε : ℝ}
    (maps : MapsTo areaCoordinate (ball (0:ℝ) ρ) (ball (1:ℝ) η))
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) areaCoordinate (ball (0:ℝ) ρ))
    (h' : ContDiffOn ℝ (⊤ : ℕ∞) (deriv areaCoordinate) (ball (0:ℝ) ρ))
    (bd : ∀ n u, u ∈ ball (0:ℝ) ρ → ‖iteratedDeriv n areaCoordinate u‖ ≤ D n)
    (bd' : ∀ n u, u ∈ ball (0:ℝ) ρ → ‖iteratedDeriv n (deriv areaCoordinate) u‖ ≤ D (n+1))
    (he : 0 ≤ ε) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball (1:ℝ) η))
    (bf : ∀ n b, b ∈ ball (1:ℝ) η → ‖iteratedDeriv n f b‖ ≤ C n * ε) :
    let v := fun u => deriv areaCoordinate u • f (areaCoordinate u)
    ContDiffOn ℝ (⊤ : ℕ∞) v (ball (0:ℝ) ρ) ∧
      ∀ n u, u ∈ ball (0:ℝ) ρ →
        ‖iteratedDeriv n v u‖ ≤ scalarProductCost (fun i => D (i+1)) (compositeCost C D) n * ε := by
  have comp := hf.comp hc maps
  exact ⟨h'.smul comp,scalar_product_bound isOpen_ball h' comp bd'
    (composite_bound isOpen_ball isOpen_ball hc hf maps he bf bd)⟩

end Ricci5.Kummer.RealGeometry
