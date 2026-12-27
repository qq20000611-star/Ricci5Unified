import Ricci5.KummerFibreAverage
import Ricci5.KummerReferenceProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For a weighted product volume on the actual reference cap, the Hilbert
fibre projection is the usual fibre integral when tested against functions on
the circle. The axial density is incorporated into the marginal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Manifold
namespace Ricci5.Kummer.MovingDisk
open RealGeometry Ricci5.FibreAverage
private local instance (b : Tip) (a : Cut) : MeasurableSpace (AxialTruncation b (fun _ => a) (smoothConstant a)) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (AxialTruncation b (fun _ => a) (smoothConstant a)) := ⟨rfl⟩
private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩
private local instance : MeasurableSpace Resolved := borel _
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem product_average_pair (b : Tip) (a : Cut) (μ : Measure Circle) (ν : Measure (disk b a))
    [SFinite μ] [SFinite ν]
    (ρ : AxialTruncation b (fun _ => a) (smoothConstant a) → ℝ≥0) (hρ : Measurable ρ) :
    let σ := (referenceProductMeasure b a μ ν).withDensity (fun x => (ρ x : ℝ≥0∞))
    let π := basePoint b (fun _ => a) (smoothConstant a)
    let hp : Measurable π := (basePoint_smooth b _ _).continuous.measurable
    ∀ (u : Lp ℝ 2 σ) (φ : Lp ℝ 2 (σ.map π)),
      ⟪average σ hp u,φ⟫_ℝ = ∫ z, (∫ y, let x := (referenceProduct b a).symm (z,y)
        (ρ x:ℝ)*u x ∂ν)*φ z ∂μ := by
  intro σ π hp u φ
  let F (x : AxialTruncation b (fun _ => a) (smoothConstant a)) := u x*φ (π x)
  have pres : MeasurePreserving π σ (σ.map π) := ⟨hp,rfl⟩
  have hi : Integrable F σ := by
    apply (L2.integrable_inner (𝕜:=ℝ) u (pullBase σ hp φ)).congr
    filter_upwards [Lp.coeFn_compMeasurePreserving φ pres] with x hx
    change ⟪u x,(Lp.compMeasurePreserving π pres φ) x⟫_ℝ=_
    rw [hx]
    simp [F,Function.comp_apply,mul_comm]
  have prodInt := (integrable_withDensity_iff_integrable_smul hρ).mp hi
  rw [Ricci5.FibreAverage.average_pair]
  change ∫ x, F x ∂(referenceProductMeasure b a μ ν).withDensity (fun x => (ρ x:ℝ≥0∞))=_
  rw [integral_withDensity_eq_integral_smul hρ F,reference_integral_eq_iterated b a μ ν _ prodInt]
  apply integral_congr_ae
  filter_upwards with z
  rw [←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  change (ρ _ : ℝ)*(u _*φ z)=(ρ _ : ℝ)*u _*φ z
  ring

end Ricci5.Kummer.MovingDisk
