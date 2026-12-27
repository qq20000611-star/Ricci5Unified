import Ricci5.KummerA3Actions

/-! # Pointwise Gram inversion preserves the axial scaled Hölder space -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Type*} {V P Γ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [PseudoMetricSpace P] {α D K : ℝ} {G : Z →L[ℝ] Z}

/-- S is the physical axial space-time set, P the fixed unit chart
    and Γ the chart centres. The local factor is normally a²/A. -/
structure Multiplier (Z S V P Γ : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] (α : ℝ) where
  read : Z → S → V
  separates : Function.Injective read
  point : Γ → P → S
  domain : Γ → Set P
  scale : Γ → ℝ
  L : ℝ
  N : ℝ
  ln : 0 ≤ L
  nn : 0 ≤ N
  box : ∀ z γ, BoxBound (domain γ) α
    (fun x => scale γ • read z (point γ x)) (L*‖z‖)
  norm : ∀ z B, 0 ≤ B → (∀ γ, BoxBound (domain γ) α
    (fun x => scale γ • read z (point γ x)) B) → ‖z‖ ≤ N*B
  all : ∀ f : S → V, (∃ B : ℝ, ∀ γ, BoxBound (domain γ) α
    (fun x => scale γ • f (point γ x)) B) → ∃ z, read z = f

variable {a : Multiplier Z S V P Γ α}

/-- Only pointwise invertibility and Hölder control of the inverse
    matrix are requested. G will be the product C ∘ M. -/
structure Gram (a : Multiplier Z S V P Γ α) (G : Z →L[ℝ] Z) (D : ℝ) where
  matrix : S → V ≃L[ℝ] V
  nn : 0 ≤ D
  acts : ∀ z s, a.read (G z) s = matrix s (a.read z s)
  bound : ∀ γ, BoxBound (a.domain γ) α
    (fun x => (matrix (a.point γ x)).symm.toContinuousLinearMap) D

namespace Gram
variable (g : Gram a G D)
def inverse (g : Gram a G D) (z : Z) (s : S) := (g.matrix s).symm (a.read z s)

theorem box (z : Z) (γ : Γ) :
    BoxBound (a.domain γ) α (fun x => a.scale γ • g.inverse z (a.point γ x))
      (2*D*(a.L*‖z‖)) := by
  have h := holder_action g.nn (mul_nonneg a.ln (norm_nonneg _)) (g.bound γ) (a.box z γ)
  simpa only [inverse,ContinuousLinearEquiv.coe_coe,map_smul] using h

theorem bijective (g : Gram a G D) : Function.Bijective G := by
  constructor
  · intro u v eq
    apply a.separates
    ext s
    exact (g.matrix s).injective ((g.acts u s).symm.trans
      ((congrArg (fun y => a.read y s) eq).trans (g.acts v s)))
  intro z
  obtain ⟨v,h⟩ := a.all (g.inverse z) ⟨_,g.box z⟩
  refine ⟨v,a.separates ?_⟩
  funext s
  rw [g.acts,h,inverse,ContinuousLinearEquiv.apply_symm_apply]

theorem solve (g : Gram a G D) (z : Z) : ∃! v, G v = z := g.bijective.existsUnique z

end Gram

end Ricci5.Kummer.MovingCap
