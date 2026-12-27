import Ricci5.KummerB3TwoForms

/-! # L² of two-forms in a measurable orthonormal frame -/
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

abbrev Space (μ : Measure X) := Lp Fibre 2 μ

def model (μ : Measure X) : FormSpace μ (Space μ) where
  val u x := decode (u x)
  sub u v := by
    filter_upwards [Lp.coeFn_sub u v] with x e
    rw [e,Pi.sub_apply,map_sub]
  smul c u := by
    filter_upwards [Lp.coeFn_smul c u] with x e
    rw [e,Pi.smul_apply,map_smul]
  skew u := Eventually.of_forall fun x => skew (u x)
  eval u v := by
    change ⟪u,v⟫ = ∫ x, pair (unpack (u x)) (unpack (v x)) ∂μ
    simp only [duality,L2.inner_def]
  integrable u v := by
    change Integrable (fun x => pair (unpack (u x)) (unpack (v x))) μ
    simp only [duality]
    exact L2.integrable_inner u v

theorem val_model (v : Space μ) (x : X) : (model μ).val v x = unpack (v x) := rfl

end TwoForms
end Ricci5.Kummer.Projection.Tensor

