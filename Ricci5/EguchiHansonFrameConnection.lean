import Ricci5.EguchiHansonCartan
import Ricci5.CoframeConnection

/-! The Cartan forms produce the Christoffel symbols of the actual
Eguchi--Hanson metric, in the coframe adapted to the three primitives. -/
noncomputable section
open Set Filter Function Matrix Topology
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric PeriodForm

theorem adapted_rotation {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (j : Fin 4) :
    let E := adaptedForm a x
    let O := orthCoframe a x
    E 0 j=O 0 j ∧ E 1 j=Real.cos (x 3)*O 1 j+Real.sin (x 3)*O 2 j ∧
    E 2 j= -Real.sin (x 3)*O 1 j+Real.cos (x 3)*O 2 j ∧ E 3 j=O 3 j := by
  dsimp only
  have e₀ : orthCoframe a x 0 j=(x 0)^2/Real.sqrt ((x 0)^4-a^4)*dx 0 j := orthCoframe_explicit ha hx 0 j
  have e₁ : orthCoframe a x 1 j=x 0/2*dx 1 j := orthCoframe_explicit ha hx 1 j
  have e₂ : orthCoframe a x 2 j=x 0*Real.sin (x 1)/2*dx 2 j := orthCoframe_explicit ha hx 2 j
  have e₃ : orthCoframe a x 3 j=Real.sqrt ((x 0)^4-a^4)/(2*x 0)*link x 2 j := orthCoframe_explicit ha hx 3 j
  rw [e₀,e₁,e₂,e₃]
  refine ⟨rfl,?_,?_,rfl⟩
  · change angularLength a (x 0) 0*link x 0 j=_
    simp [angularLength,link]; ring
  · change angularLength a (x 0) 1*link x 1 j=_
    simp [angularLength,link]; ring

theorem adapted_metric {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) :
    metric a x=(Matrix.of (adaptedForm a x)).transpose*(Matrix.of (adaptedForm a x)) := by
  funext i j
  rw [coframe_metric ha hx,Matrix.mul_apply]
  change (∑ k,orthCoframe a x k i*orthCoframe a x k j)=∑ k,adaptedForm a x k i*adaptedForm a x k j
  obtain ⟨h₀,h₁,h₂,h₃⟩ := adapted_rotation ha hx i
  obtain ⟨k₀,k₁,k₂,k₃⟩ := adapted_rotation ha hx j
  simp only [Fin.sum_univ_four,h₀,h₁,h₂,h₃,k₀,k₁,k₂,k₃]
  linear_combination (norm := ring_nf)
    -(orthCoframe a x 1 i*orthCoframe a x 1 j+orthCoframe a x 2 i*orthCoframe a x 2 j)*
    Real.sin_sq_add_cos_sq (x 3)

/-- The connection equation is in coordinate components and uses the
inverse of the original metric in its Christoffel symbols. -/
theorem adapted_christoffel {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (b i j : Fin 4) :
    ∑ k,adaptedForm a x b k*christoffel (metric a) x k i j=
      partialDeriv (fun y => adaptedForm a y b j) i x+
        ∑ l,connectionForms a x b l i*adaptedForm a x l j := by
  let E := fun y => Matrix.of (adaptedForm a y)
  have gr : ∀ᶠ y in 𝓝 x,metric a y=(E y).transpose*E y := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    exact adapted_metric ha hy
  have tor (b i j : Fin 4) := cartan_equation ha hx.1 b i j
  exact christoffel_of_coframe gr (isUnit_iff_ne_zero.mpr (metric_posDef ha hx).det_pos.ne')
    (adapted_differentiable ha hx.1) (fun i b l => connectionForms a x b l i)
    (fun i b l => connection_skew a x b l i) tor b i j

def adaptedTwo (a : ℝ) (x : Space4) (n : Fin 3) (i j : Fin 4) :=
  wedge (adaptedForm a x 0) (adaptedForm a x n.succ) i j-
  wedge (adaptedForm a x (next n).succ) (adaptedForm a x (next (next n)).succ) i j

theorem primitive_adapted {a : ℝ} {x : Space4} (ha : 0<a) (hx : a<x 0) (n : Fin 3) (i j : Fin 4) :
    exterior (primitive a n) x i j=adaptedTwo a x n i j := by
  have hr := (ha.trans hx).ne'
  have hd : Real.sqrt ((x 0)^4-a^4)≠0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hx ha.le (by decide)))).ne'
  rw [triple_formula ha x hx]
  unfold adaptedTwo wedge
  simp only [adaptedForm_zero,adaptedForm_succ]
  fin_cases n <;> simp [next,angularLength,radialLength,discRoot,radialSlope,AngularForms.radialFactor] <;>
    field_simp [hr,hd] <;> ring

end Ricci5.EguchiHanson.AngularForms
