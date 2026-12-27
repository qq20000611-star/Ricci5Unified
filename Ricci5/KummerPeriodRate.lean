import Ricci5.KummerPeriodCurrent
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Entrywise differentiation of the Green current in local normal
frames. Directions are tangent vectors in a manifold, with ordinary
scalar derivatives taken using mvfderiv. -/
noncomputable section
open Manifold Set Filter Matrix
open scoped Manifold Topology ContDiff
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ E L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace L M]
  {x : M} {v : TangentSpace I x}

def Rate {x : M} (v : TangentSpace I x) (f : M → ℝ) (d : ℝ) : Prop :=
  MDifferentiableAt I 𝓘(ℝ,ℝ) f x ∧ mvfderiv I f x v=d

namespace Rate
variable {f g : M → ℝ} {a b : ℝ}

theorem const (v : TangentSpace I x) (c : ℝ) : Rate v (fun _ => c) 0 :=
  ⟨mdifferentiableAt_const,by rw [mvfderiv_const]; rfl⟩

theorem add (h : Rate v f a) (k : Rate v g b) : Rate v (fun y => f y+g y) (a+b) := by
  refine ⟨h.1.add k.1,?_⟩
  rw [mvfderiv_fun_add h.1 k.1,ContinuousLinearMap.add_apply,h.2,k.2]

theorem sub (h : Rate v f a) (k : Rate v g b) : Rate v (fun y => f y-g y) (a-b) := by
  refine ⟨h.1.sub k.1,?_⟩
  rw [mvfderiv_fun_sub h.1 k.1,ContinuousLinearMap.sub_apply,h.2,k.2]

theorem mul (h : Rate v f a) (k : Rate v g b) : Rate v (fun y => f y*g y) (a*g x+f x*b) := by
  refine ⟨h.1.mul k.1,?_⟩
  rw [mvfderiv_fun_mul h.1 k.1,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h.2,k.2,
    smul_eq_mul,smul_eq_mul]
  ring

theorem scale (c : ℝ) (h : Rate v f a) : Rate v (fun y => c*f y) (c*a) := by
  simpa using! (const v c).mul h

theorem half (h : Rate v f a) : Rate v (fun y => f y/2) (a/2) := by
  simpa only [div_eq_mul_inv,mul_comm (2:ℝ)⁻¹] using! h.scale (2:ℝ)⁻¹

theorem sum {f : Fin 4 → M → ℝ} {a : Fin 4 → ℝ}
    (h : ∀ i, Rate v (f i) (a i)) :
    Rate v (fun y => ∑ i, f i y) (∑ i, a i) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem pair_deriv {A B : M → Mat4} {D F : Mat4}
    (h : ∀ i j, Rate v (fun y => A y i j) (D i j))
    (k : ∀ i j, Rate v (fun y => B y i j) (F i j)) :
    Rate v (fun y => tensorPair (A y) (B y)) (tensorPair D (B x)+tensorPair (A x) F) := by
  simp only [tensorPair,← Finset.sum_add_distrib]
  exact sum (fun i => sum (fun j => (h i j).mul (k i j)))

end Rate

end Ricci5.PeriodMoments.PeriodForm
