import Ricci5.EguchiHansonLinkBox
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Continuity and differentiation of finite-volume angular pairings. -/
noncomputable section
open Set MeasureTheory Function Filter Topology Metric
namespace Ricci5.EguchiHanson.Link

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem slice {S : Set X} {T : Set Y} {f : X → Y → ℝ}
    (cf : ContinuousOn (uncurry f) (S ×ˢ T)) {x : X} (hx : x∈S) : ContinuousOn (f x) T :=
  cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)

theorem parameter_integral {S : Set X} {T : Set Y} {f : X → Y → ℝ}
    (hs : IsCompact S) (ht : IsCompact T) (cf : ContinuousOn (uncurry f) (S ×ˢ T)) :
    ContinuousOn (fun x => ∫ y in T, f x y ∂μ) S := by
  obtain ⟨K,hK⟩ := (hs.prod ht).exists_bound_of_continuousOn cf
  intro x hx
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => K)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (slice cf hw).aestronglyMeasurable ht.measurableSet
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [ae_restrict_mem (μ:=μ) ht.measurableSet] with y hy
    exact hK (w,y) ⟨hw,hy⟩
  · exact integrableOn_const ht.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem (μ:=μ) ht.measurableSet] with y hy
    exact (cf.comp (continuous_id.prodMk continuous_const).continuousOn
      (s:=S) (fun _ hw => ⟨hw,hy⟩)) x hx

theorem parameter_derivative {a b : ℝ} {T : Set Y} {f g : ℝ → Y → ℝ}
    (ht : IsCompact T) (cf : ContinuousOn (uncurry f) (Icc a b ×ˢ T))
    (cg : ContinuousOn (uncurry g) (Icc a b ×ˢ T))
    (d : ∀ y∈T, ∀ s∈Ioo a b, HasDerivAt (fun u => f u y) (g s y) s)
    {t : ℝ} (h : t∈Ioo a b) :
    HasDerivAt (fun u => ∫ y in T, f u y ∂μ) (∫ y in T, g t y ∂μ) t := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod ht).exists_bound_of_continuousOn cg
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds h)
  have h' := Ioo_subset_Icc_self h
  have di := (slice cf h').integrableOn_compact (μ:=μ) ht
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g) (ball_mem_nhds t he) _ di
    ((slice cg h').aestronglyMeasurable ht.measurableSet) _
    (integrableOn_const (C:=K) ht.measure_lt_top.ne) _).2
  · filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
    exact (slice cf (Ioo_subset_Icc_self hs)).aestronglyMeasurable ht.measurableSet
  · filter_upwards [ae_restrict_mem (μ:=μ) ht.measurableSet] with y hy s hs
    exact hK (s,y) ⟨Ioo_subset_Icc_self (sub hs),hy⟩
  · filter_upwards [ae_restrict_mem (μ:=μ) ht.measurableSet] with y hy s hs
    exact d y hy s (sub hs)

end Ricci5.EguchiHanson.Link
