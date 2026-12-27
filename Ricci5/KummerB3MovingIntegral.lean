import Ricci5.KummerB3Pairing

/-! # The integral of the moving constraint, differentiated twice -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

open Set Filter Topology MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]


def Joint (f : ℝ → X → ℝ) (U : Set ℝ) :=
  ContinuousOn (Function.uncurry f) (U ×ˢ (Set.univ : Set X))

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem Joint.slice {f : ℝ → X → ℝ} {U : Set ℝ} (h : Joint f U) {s} (hs : s ∈ U) :
    Continuous (f s) :=
  ContinuousOn.comp_continuous (g:=Function.uncurry f) (f:=fun x => (s,x))
    (s:=U ×ˢ Set.univ) h (continuous_const.prodMk continuous_id)
    (fun x => ⟨hs,mem_univ x⟩)

theorem differentiate {U : Set ℝ} (o : IsOpen U) {f F : ℝ → X → ℝ}
    (h : Joint f U) (k : Joint F U)
    (d : ∀ s ∈ U, ∀ x, HasDerivAt (fun r => f r x) (F s x) s)
    {s} (hs : s ∈ U) :
    Integrable (F s) μ ∧ HasDerivAt (fun r => ∫ x, f r x ∂μ) (∫ x, F s x ∂μ) s := by
  obtain ⟨K,hk,mem,sub⟩ := exists_compact_subset o hs
  have kk := hk.prod (isCompact_univ (X := X))
  obtain ⟨C,b⟩ := kk.exists_bound_of_continuousOn
    (ContinuousOn.mono k (prod_mono sub Subset.rfl))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (mem_interior_iff_mem_nhds.mp mem) _
    ((h.slice hs).integrable_of_hasCompactSupport (.of_compactSpace _))
    (k.slice hs).aestronglyMeasurable _ (integrable_const C)
  · exact Eventually.of_forall fun x r hr => d r (sub hr) x
  · filter_upwards [o.mem_nhds hs] with t ht using (h.slice ht).aestronglyMeasurable
  · exact Eventually.of_forall fun x r hr => b (r,x) ⟨hr,mem_univ _⟩

/-- In the transported marking, density is the ratio to the central
volume. Joint continuity is needed only for scalar contractions. -/
structure Motion (μ : Measure X) (q : X → Curve) where
  U : Set ℝ
  domain : IsOpen U
  origin : 0 ∈ U
  jet : ∀ t ∈ U, ∀ x, (q x).At t
  ratio : ∀ x, (q x).density 0 = 1
  value : Joint (fun s x => (q x).φ s) U
  first : Joint (fun s x => (q x).φ' s) U
  second : Joint (fun s x => (q x).φ'' s) U
  constraint : ∀ t ∈ U, (∫ x, (q x).φ t ∂μ) = 0

namespace Motion
variable {q : X → Curve} (m : Motion μ q)
include m

theorem first_zero {s} (hs : s ∈ m.U) :
    Integrable (fun x => (q x).φ' s) μ ∧ (∫ x, (q x).φ' s ∂μ) = 0 := by
  obtain ⟨a,b⟩ := differentiate (μ := μ) m.domain m.value m.first
    (fun t ht x => ((q x).moving (m.jet t ht x)).1) hs
  have e : (fun r => ∫ x, (q x).φ r ∂μ) =ᶠ[𝓝 s] fun _ => 0 :=
    (eventually_mem_set.mpr (m.domain.mem_nhds hs)).mono (fun t ht => m.constraint t ht)
  exact ⟨a,b.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)⟩

theorem second_zero :
    Integrable (fun x => (q x).φ'' 0) μ ∧ (∫ x, (q x).φ'' 0 ∂μ) = 0 := by
  obtain ⟨a,b⟩ := differentiate (μ := μ) m.domain m.first m.second
    (fun t ht x => ((q x).moving (m.jet t ht x)).2) m.origin
  have e : (fun r => ∫ x, (q x).φ' r ∂μ) =ᶠ[𝓝 0] fun _ => 0 :=
    (eventually_mem_set.mpr (m.domain.mem_nhds m.origin)).mono (fun t ht => (m.first_zero ht).2)
  exact ⟨a,b.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)⟩

end Motion
end Ricci5.Kummer.Projection.Tensor
