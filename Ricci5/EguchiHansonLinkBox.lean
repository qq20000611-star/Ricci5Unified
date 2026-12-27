import Ricci5.EguchiHansonLinkEnergy

/-! Integration on the Euler rectangle. These are integrals of top
forms, so there is no extra sine factor in the three-dimensional integral. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

abbrev Angle := ℝ × ℝ × ℝ
abbrev polar := Icc (0:ℝ) Real.pi
abbrev az := Icc (0:ℝ) (2*Real.pi)
abbrev box := polar ×ˢ az ×ˢ az

theorem compact_box : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
theorem measurable_box : MeasurableSet box := compact_box.measurableSet

def integral (f : Angle → ℝ) := ∫ y in box, f y

theorem eq_integral {f : Angle → ℝ} (hf : ContinuousOn f box) :
    integral f=∫ t in polar, ∫ p in az, ∫ q in az, f (t,p,q) := by
  unfold integral
  rw [Measure.volume_eq_prod, setIntegral_prod f (hf.integrableOn_compact compact_box)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h : ContinuousOn (fun u : ℝ × ℝ => f (t,u)) (az ×ˢ az) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht,hy⟩)
  exact setIntegral_prod _ (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

theorem flux_x {f : Angle → ℝ} (hf : ContinuousOn f box)
    (zero : ∀ p∈az, ∀ q∈az, (∫ t in polar, f (t,p,q))=0) : integral f=0 := by
  have h : Integrable f ((volume.restrict polar).prod (volume.restrict (az ×ˢ az))) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact compact_box
  unfold integral
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_symm f h]
  apply setIntegral_eq_zero_of_forall_eq_zero
  exact fun u hu => zero u.1 hu.1 u.2 hu.2

theorem flux_y {f : Angle → ℝ} (hf : ContinuousOn f box)
    (zero : ∀ t∈polar, ∀ q∈az, (∫ p in az, f (t,p,q))=0) : integral f=0 := by
  unfold integral
  rw [Measure.volume_eq_prod, setIntegral_prod f (hf.integrableOn_compact compact_box)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have h : ContinuousOn (fun u : ℝ × ℝ => f (t,u)) (az ×ˢ az) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht,hy⟩)
  have hi : Integrable (fun u : ℝ × ℝ => f (t,u)) ((volume.restrict az).prod (volume.restrict az)) := by
    rw [Measure.prod_restrict]
    exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_symm _ hi]
  exact setIntegral_eq_zero_of_forall_eq_zero (fun q hq => zero t ht q hq)

theorem flux_z {f : Angle → ℝ} (hf : ContinuousOn f box)
    (zero : ∀ t∈polar, ∀ p∈az, (∫ q in az, f (t,p,q))=0) : integral f=0 := by
  rw [eq_integral hf]
  exact setIntegral_eq_zero_of_forall_eq_zero
    (fun t ht => setIntegral_eq_zero_of_forall_eq_zero (fun p hp => zero t ht p hp))

theorem line {f g : ℝ → ℝ} {l : ℝ} (hl : 0≤l)
    (dg : ∀ s∈Icc 0 l, HasDerivAt g (f s) s) (cf : ContinuousOn f (Icc 0 l))
    (same : g l=g 0) : (∫ s in Icc 0 l, f s)=0 := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hl]; exact dg)
      (cf.intervalIntegrable_of_Icc hl),same,sub_self]

end Ricci5.EguchiHanson.Link
