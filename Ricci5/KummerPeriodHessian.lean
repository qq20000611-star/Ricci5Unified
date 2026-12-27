import Ricci5.KummerRepresentativeDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! B3 lines 648-651. Differentiate the period pairing in a fixed
Hilbert space. G is the metric density on two-forms, C the moving
index-raising action of a fixed symmetric test. The term Q is its
negative derivative, the action of the squared deformation. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : Submodule ℝ H) [P.HasOrthogonalProjection]

variable {t : ℝ} {G C : ℝ → End H} {A B u w : ℝ → H} {L Q : End H} {p q : H}

def tested (G C : ℝ → End H) (A B : ℝ → H) (s : ℝ) :=
  (-1/2:ℝ)*⟪G s (C s (A s)),B s⟫

def quadratic (L : End H) (a b p q : H) :=
  (-1/2:ℝ)*(⟪p,L b⟫ + ⟪L a,q⟫)

theorem cancel_exact {a : H} (z : a ∈ Pᗮ) (b : H) :
    ⟪P.starProjection a,b⟫=0 ∧ ⟪a,P.starProjection b⟫=0 := by
  have e := P.starProjection_apply_eq_zero_iff.mpr z
  rw [← P.inner_starProjection_left_eq_right,e,inner_zero_left]
  exact ⟨rfl,rfl⟩

theorem hessian (e : G t=1) (d : HasDerivAt G (-L) t)
    (f : C t=L) (c : HasDerivAt C (-Q) t)
    (h : HasDerivAt u p t) (k : HasDerivAt w q t)
    (a : ∀ᶠ s in 𝓝 t, represents P (G s) (u s) (A s))
    (b : ∀ᶠ s in 𝓝 t, represents P (G s) (w s) (B s))
    (adj : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫)
    (harm : L (A t) ∈ Pᗮ) (opposite : ⟪L (A t),L (B t)⟫=0) :
    HasDerivAt (tested G C A B)
      (quadratic L (A t) (B t) (standard P p) (standard P q) +
        (1/2:ℝ)*⟪Q (A t),B t⟫) t := by
  have da := tracefree_derivative P e d h a
  have db := tracefree_derivative P e d k b
  have r := ((d.clm_apply (c.clm_apply da)).inner ℝ db).const_mul (-1/2:ℝ)
  obtain ⟨z₁,z₂⟩ := cancel_exact P harm (L (B t))
  apply r.congr_deriv
  rw [e,f,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,quadratic,
    inner_add_left,inner_add_left,inner_neg_left,inner_neg_left,
    adj (L (A t)) (B t),adj (standard P p+P.starProjection (L (A t))) (B t),
    inner_add_left,inner_add_right,opposite,z₁,z₂]
  ring

theorem adjusted_second_derivative {du : ℝ → ℝ}
    (test : du =ᶠ[𝓝 t] tested G C A B)
    (e : G t=1) (d : HasDerivAt G (-L) t)
    (f : C t=L) (c : HasDerivAt C (-Q) t)
    (h : HasDerivAt u p t) (k : HasDerivAt w q t)
    (a : ∀ᶠ s in 𝓝 t, represents P (G s) (u s) (A s))
    (b : ∀ᶠ s in 𝓝 t, represents P (G s) (w s) (B s))
    (adj : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫)
    (harm : L (A t) ∈ Pᗮ) (opposite : ⟪L (A t),L (B t)⟫=0) :
    deriv du t + (-1/2:ℝ)*⟪Q (A t),B t⟫ =
      quadratic L (A t) (B t) (standard P p) (standard P q) := by
  rw [((hessian P e d f c h k a b adj harm opposite).congr_of_eventuallyEq test).deriv]
  ring

end Ricci5.PeriodMoments.Harmonic
