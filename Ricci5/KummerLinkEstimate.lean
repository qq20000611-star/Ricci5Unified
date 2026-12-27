import Ricci5.KummerLinkContinuous

/-! Full three-dimensional helicity estimate on the Euler rectangle for finite angular expansions. No integrability hypothesis on the sum is needed. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


variable {ι : Type*} (s : Finset ι) (w : ι → Wave)

theorem density_int (hs : SeriesOK s w) : IntegrableOn (density (form s w)) box := by
  have hm : AEStronglyMeasurable (density (form s w)) (volume.restrict box) :=
    (((numerator_cont s w).aestronglyMeasurable measurable_box).aemeasurable.div
      (continuous_sin.comp continuous_fst).aemeasurable).aestronglyMeasurable
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm ⊢
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := π))] with x hx
    have h : ContinuousOn (fun y : Tor => numerator (form s w) (x,y)) square :=
      (numerator_cont s w).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hy => ⟨hx,hy⟩)
    exact (h.div_const (sin x)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  · have hi : IntegrableOn (fun x => ∑ i ∈ s,
        weight (w i) * eng (w i).b (w i).m (w i).n x) polar :=
      integrable_finsetSum _ (fun i _ => (w i).finite.int.const_mul _)
    refine hi.congr_fun ?_ measurableSet_Icc
    intro x hx
    dsimp only
    rw [← energy_slice s w hs x hx]
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro y _
    exact (Real.norm_of_nonneg (density_pos _ x hx y)).symm

theorem integral_wedge (hs : SeriesOK s w) :
    integral (dot (form s w) (exterior (form s w))) = ∑ i ∈ s, signed (w i) := by
  have hi := (cont_dot (form_cont s w) (exterior_cont s w)).integrableOn_compact
    (μ := volume) compact_box
  unfold integral
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, setIntegral_congr_fun measurableSet_Icc (wedge_slice s w hs),
    integral_finsetSum s (fun i _ => (hel_int (w i).b (w i).m (w i).n).const_mul (weight (w i)))]
  simp only [integral_const_mul, signed]

theorem integral_energy (hs : SeriesOK s w) :
    integral (density (form s w)) = ∑ i ∈ s, cost (w i) := by
  have hi := density_int s w hs
  unfold integral
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, setIntegral_congr_fun measurableSet_Icc (energy_slice s w hs),
    integral_finsetSum s (fun i _ => (w i).finite.int.const_mul (weight (w i)))]
  simp only [integral_const_mul, cost]

theorem link_estimate (hs : SeriesOK s w) :
    |integral (dot (form s w) (exterior (form s w)))| ≤ integral (density (form s w)) := by
  rw [integral_wedge s w hs, integral_energy s w hs]
  exact sum_bound s w


end Ricci5.EguchiHanson.Link.Mode
