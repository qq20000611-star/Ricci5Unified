import Ricci5.KummerB3TwoSpace

/-! # Multiplication by a bounded measurable family of fibre maps -/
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

abbrev Operator := Fibre →L[ℝ] Fibre

theorem multiplier (μ : Measure X) (A : X → Operator) (h : Measurable A)
    (C : ℝ) (k : ∀ x, ‖A x‖ ≤ C) :
    ∃ L : End (Space μ), ∀ f, ⇑(L f) =ᵐ[μ] fun x => A x (f x) := by
  have b (f : Space μ) (x) : ‖A x (f x)‖ ≤ C*‖f x‖ :=
    (A x).le_of_opNorm_le (k x) _
  have d (f : Space μ) : MemLp (fun x => A x (f x)) 2 μ := by
    apply (Lp.memLp f).of_le_mul _ (Eventually.of_forall (b f))
    have t : Continuous (fun p : Operator × Fibre => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (t.measurable.comp (h.prodMk (Lp.stronglyMeasurable f).measurable)).aestronglyMeasurable
  let T (f : Space μ) := (d f).toLp _
  have r (f : Space μ) : ⇑(T f) =ᵐ[μ] fun x => A x (f x) := (d f).coeFn_toLp
  let l : Space μ →ₗ[ℝ] Space μ := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [r (f+g),r f,r g,Lp.coeFn_add f g,Lp.coeFn_add (T f) (T g)] with x a m n v w
      rw [a,v,w,Pi.add_apply,Pi.add_apply,m,n,map_add]
    map_smul' := by
      intro c f
      change T (c • f) = c • T f
      apply Lp.ext
      filter_upwards [r (c • f),r f,Lp.coeFn_smul c f,Lp.coeFn_smul c (T f)] with x a m v w
      rw [a,v,w,Pi.smul_apply,Pi.smul_apply,m,map_smul] }
  refine ⟨l.mkContinuous C (fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_),r⟩
  filter_upwards [r f] with x e
  change ‖T f x‖ ≤ _
  rw [e]
  exact b f x

end TwoForms
end Ricci5.Kummer.Projection.Tensor

