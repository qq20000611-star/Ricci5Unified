import Ricci5.KummerB3TwoMultiplier

/-! # From pointwise actions in a compact frame family to endomorphisms -/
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

abbrev Action := Mat →ₗ[ℝ] Mat

def convertOp (T : Action) : Operator :=
  LinearMap.toContinuousLinearMap (encode.comp (T.comp decode))

theorem applyOp (T : Action) (p : ∀ M : Mat, Mᵀ = -M → (T M)ᵀ = -T M) (u : Fibre) :
    unpack (convertOp T u) = T (unpack u) := read _ (p _ (skew u))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem lift (μ : Measure X) (key : X → K) (hk : @Measurable X K _ (borel K) key)
    (T : K → Action) (c : ∀ M, Continuous (fun y => T y M))
    (p : ∀ x M, Mᵀ = -M → (T (key x) M)ᵀ = -T (key x) M) :
    ∃ L : End (Space μ), ∀ h, (model μ).val (L h) =ᵐ[μ] fun x => T (key x) ((model μ).val h x) := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  have d : Continuous (fun y => convertOp (T y)) := by
    apply continuous_clm_apply.mpr
    intro u
    exact encode.continuous_of_finiteDimensional.comp (c (decode u))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn d.continuousOn
  obtain ⟨L,e⟩ := multiplier μ (fun x => convertOp (T (key x))) (d.measurable.comp hk) C
    (fun x => hC _ (mem_univ _))
  refine ⟨L,fun f => ?_⟩
  filter_upwards [e f] with x h
  rw [val_model,h,applyOp _ (p x)]
  rfl

def starAction : Action where
  toFun := hodge
  map_add' := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hodge,add_comm]
  map_smul' := by
    intro r a
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hodge]

theorem star_exists (μ : Measure X) :
    ∃ L : End (Space μ), StarOn (model μ) L := by
  refine lift μ (fun _ => ()) measurable_const (fun _ => starAction)
    (fun _ => continuous_const) ?_
  intro _ A _
  change (hodge A)ᵀ = -hodge A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodge]

end TwoForms
end Ricci5.Kummer.Projection.Tensor

