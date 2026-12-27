import Ricci5.KummerB3TwoAction

/-! # Constructing the full path of L² operators from framed metric data -/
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

/-- K can be the union of finitely many compact chart closures.
A measurable choice of chart at each point suffices. -/
structure FieldPath (K X : Type*) [TopologicalSpace K] [MeasurableSpace X] where
  g : ℝ → X → Mat
  U : ℝ → X → Mat
  W : X → Mat
  center : ∀ x, g 0 x = 1
  positive : ∀ᶠ s in 𝓝 0, ∀ x, (g s x).PosDef
  metric : ∀ᶠ s in 𝓝 0, ∀ x, HasDerivAt (fun t => g t x) (U s x) s
  accel : ∀ x, HasDerivAt (fun s => U s x) (W x) 0
  frames : ∀ᶠ s in 𝓝 0, ∃ f : MetricFrames K X (fun t x => (g t x)⁻¹) U
    (fun t x => Real.sqrt (g t x).det) s, @Measurable X K _ (borel K) f.key

namespace FieldPath
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (p : FieldPath K X) (μ : Measure X)

theorem maps :
    ∃ G C : ℝ → End (Space μ), ∀ᶠ t in 𝓝 0,
      (∀ h, (model μ).val (G t h) =ᵐ[μ] fun x =>
        change (p.g t x)⁻¹ (Real.sqrt (p.g t x).det) ((model μ).val h x)) ∧
        (model μ).Acts (C t) (fun x => p.U t x*(p.g t x)⁻¹) := by
  obtain ⟨s,hs,e⟩ := eventually_iff_exists_mem.mp (p.frames.and p.positive)
  have a (t) (ht : t ∈ s) := let f := (e t ht).1.choose
    operators μ f (e t ht).1.choose_spec
      (fun x => isHermitian_iff_isSymm.mp ((e t ht).2 x).inv.isHermitian)
  choose! G C h using a
  exact ⟨G,C,eventually_iff_exists_mem.mpr ⟨s,hs,h⟩⟩

def data : MetricData K (model μ) where
  g := p.g
  U := p.U
  W := p.W
  G := (p.maps μ).choose
  C := (p.maps μ).choose_spec.choose
  center := p.center
  positive := p.positive
  metric := p.metric
  accel := p.accel
  frames := p.frames.mono fun _ h => ⟨h.choose⟩
  density := (p.maps μ).choose_spec.choose_spec.mono fun _ h => h.1
  slots := (p.maps μ).choose_spec.choose_spec.mono fun _ h => h.2

def path : MetricPath (model μ) := (p.data μ).path

theorem velocity : (p.path μ).U = p.U := rfl
theorem acceleration : (p.path μ).W = p.W := rfl
theorem metric_eq : (p.path μ).g = p.g := rfl

end FieldPath
end TwoForms
end Ricci5.Kummer.Projection.Tensor

