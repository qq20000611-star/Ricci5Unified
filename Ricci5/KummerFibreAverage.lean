import Ricci5.KummerAxialReference
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Holder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Fibre averaging over the axial projection, for the actual total measure.
The adjoint of isometric pullback gives the conditional fibre average with
respect to the axial marginal. Tests need no choice of pointwise L² sections. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace Manifold
namespace Ricci5.FibreAverage

variable {M Z : Type*} [MeasurableSpace M] [MeasurableSpace Z] (μ : Measure M) {π : M → Z} (hp : Measurable π)

def pullBase : Lp ℝ 2 (μ.map π) →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ π (show MeasurePreserving π μ (μ.map π) from ⟨hp,rfl⟩)

def average : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.map π) :=
  (pullBase μ hp).toContinuousLinearMap.adjoint

theorem average_pair (u : Lp ℝ 2 μ) (φ : Lp ℝ 2 (μ.map π)) :
    ⟪average μ hp u,φ⟫_ℝ=∫ x, u x*φ (π x) ∂μ := by
  rw [average,ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  have pres : MeasurePreserving π μ (μ.map π) := ⟨hp,rfl⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving φ pres] with x hx
  change ⟪u x,(Lp.compMeasurePreserving π pres φ) x⟫_ℝ=_
  rw [hx]
  simp [Function.comp_apply,mul_comm]

theorem average_pullBase (φ : Lp ℝ 2 (μ.map π)) : average μ hp (pullBase μ hp φ)=φ := by
  apply ext_inner_right ℝ
  intro ψ
  rw [average,ContinuousLinearMap.adjoint_inner_left]
  exact (pullBase μ hp).inner_map_map φ ψ

def scalarMult {M : Type*} [MeasurableSpace M] (ν : Measure M) (f : Lp ℝ ⊤ ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := (ContinuousLinearMap.mul ℝ ℝ).holderL ν ⊤ 2 2 f

theorem scalarMult_pair {M : Type*} [MeasurableSpace M] (ν : Measure M)
    (f : Lp ℝ ⊤ ν) (u v : Lp ℝ 2 ν) :
    ⟪scalarMult ν f u,v⟫_ℝ=∫ x, (f x*u x)*v x ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2) f u] with x hx
  change ⟪(ContinuousLinearMap.mul ℝ ℝ).holder 2 f u x,v x⟫_ℝ=_
  rw [hx]
  simp [mul_comm]

/-- A multiplier on the full fibre, a Gram coefficient on the circle,
and a moving test density on the full fibre. -/
def rankOne (m : Lp ℝ ⊤ μ) (g : Lp ℝ ⊤ (μ.map π)) (q : Lp ℝ ⊤ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (scalarMult μ m).comp ((pullBase μ hp).toContinuousLinearMap.comp
    ((scalarMult (μ.map π) g).comp ((average μ hp).comp (scalarMult μ q))))

theorem rankOne_pair (m : Lp ℝ ⊤ μ) (g : Lp ℝ ⊤ (μ.map π)) (q : Lp ℝ ⊤ μ)
    (u v : Lp ℝ 2 μ) :
    ⟪rankOne μ hp m g q u,v⟫_ℝ=
      ∫ z, (g z * average μ hp (scalarMult μ q u) z) * average μ hp (scalarMult μ m v) z ∂μ.map π := by
  have sym (a b : Lp ℝ 2 μ) : ⟪scalarMult μ m a,b⟫_ℝ=⟪a,scalarMult μ m b⟫_ℝ := by
    rw [scalarMult_pair,real_inner_comm (scalarMult μ m b) a,scalarMult_pair]
    apply integral_congr_ae
    filter_upwards with x
    ring
  change ⟪scalarMult μ m ((pullBase μ hp)
    (scalarMult (μ.map π) g (average μ hp (scalarMult μ q u)))),v⟫_ℝ=_
  rw [sym]
  let L := (pullBase μ hp).toContinuousLinearMap
  let a := scalarMult (μ.map π) g (average μ hp (scalarMult μ q u))
  let b := scalarMult μ m v
  have e : ⟪L a,b⟫_ℝ=⟪a,L.adjoint b⟫_ℝ := (L.adjoint_inner_right a b).symm
  exact e.trans (scalarMult_pair _ _ _ _)

end Ricci5.FibreAverage
