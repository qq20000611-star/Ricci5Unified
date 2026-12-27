import Ricci5.KummerB3Direction

/-! # A common marking for observations with different volume measures -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


namespace TwoForms

structure Presentation (F : FormSpace μ H) where
  linear : H ≃L[ℝ] Space μ
  read : ∀ v, F.val v =ᵐ[μ] (model μ).val (linear v)

namespace Presentation
variable {F : FormSpace μ H} (p : Presentation F)

def canonical (μ : Measure X) : Presentation (model μ) :=
  ⟨ContinuousLinearEquiv.refl ℝ _,fun _ => .rfl⟩

theorem isometry (u v : H) : ⟪p.linear u,p.linear v⟫ = ⟪u,v⟫ := by
  rw [(model μ).eval,F.eval]
  apply integral_congr_ae
  filter_upwards [p.read u,p.read v] with _ a b
  rw [a,b]

def conjugate : End (Space μ) →L[ℝ] End H :=
  (ContinuousLinearMap.compL ℝ H (Space μ) H p.linear.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ H (Space μ) (Space μ)).flip p.linear.toContinuousLinearMap)

theorem transport {T : X → Mat → Mat} {L : End (Space μ)}
    (h : ∀ v, (model μ).val (L v) =ᵐ[μ] fun x => T x ((model μ).val v x)) (v : H) :
    F.val (p.conjugate L v) =ᵐ[μ] fun x => T x (F.val v x) := by
  have e := p.read (p.linear.symm (L (p.linear v)))
  rw [p.linear.apply_symm_apply] at e
  refine e.trans ((h _).trans ?_)
  filter_upwards [p.read v] with x a
  rw [a]

include p in
theorem star : ∃ L : End H, StarOn F L := by
  obtain ⟨L,e⟩ := star_exists μ
  exact ⟨p.conjugate L,p.transport (T:=fun _ => hodge) e⟩

def path (r : MetricPath (model μ)) : MetricPath F where
  g := r.g
  b := r.b
  r := r.r
  U := r.U
  W := r.W
  G t := p.conjugate (r.G t)
  C t := p.conjugate (r.C t)
  unit := r.unit
  base := r.base
  inv := r.inv
  sym := r.sym
  metric := r.metric
  smooth := r.smooth
  volume := r.volume
  accel := r.accel
  density := r.density.mono fun t h =>
    p.transport (T:=fun x => change (r.b t x) (r.r t x)) h
  slots := r.slots.mono fun t h =>
    p.transport (T:=fun x => action (r.U t x * r.b t x)) h
  dG := r.dG.mono fun _ h => p.conjugate.differentiableAt.comp _ h
  dC := p.conjugate.differentiableAt.comp _ r.dC

include p in
theorem realize {A : X → Mat} (d : Direction A) :
    ∃ r : MetricPath F, r.g = (fun s x => 1 + s • A x) ∧ r.U 0 = A ∧
      (∀ᶠ s in 𝓝 0, ∀ x, (r.g s x).PosDef) := by
  obtain ⟨r,a,b,c⟩ := d.realize μ
  exact ⟨p.path r,a,b,c⟩

end Presentation
end TwoForms
end Ricci5.Kummer.Projection.Tensor

