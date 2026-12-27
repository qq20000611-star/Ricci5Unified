import Ricci5.KummerBackgroundCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compatibility of the holomorphic two-form on the entire atlas, and of the
interpolated metric on the open cover consisting of the caps and the exterior. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer
open CanonicalForm CapMetric

private theorem overlap_slope (b : Tip) {y : Resolved} (s t : Bool) (hne : s≠t)
    (hs : y∈chartSet b s) (ht : y∈chartSet b t) : (coordinates b s y).1≠0 := by
  cases s <;> cases t
  · exact (hne rfl).elim
  · exact overlap_slope_ne_zero b hs ht
  · rw [chart_transition b y ht hs]
    exact inv_ne_zero (overlap_slope_ne_zero b ht hs)
  · exact (hne rfl).elim

private theorem capChange_tensors (a S : ℝ) (s t : Bool) {p : C2} (h : s≠t → p.1≠0) :
    (∀ v w, chartForm t (fderiv ℂ (capChange s t) p v) (fderiv ℂ (capChange s t) p w)=chartForm s v w) ∧
    (∀ v, backgroundEnergy a S (capChange s t p) (fderiv ℂ (capChange s t) p v)=backgroundEnergy a S p v) := by
  by_cases eq : s=t
  · subst t
    have hc : capChange s s=id := by funext u; simp [capChange]
    simp [hc]
  · have hp := h eq
    have hc : capChange s t=affineChange := by funext u; simp [capChange,eq]
    rw [hc]
    refine ⟨fun v w => ?_,background_change a S hp⟩
    cases s <;> cases t <;> simp_all [chartForm,change_area hp]

theorem cap_tensors_change (a S : ℝ) (b c : Tip) (s t : Bool)
    [Nonempty (ChartIndex.cap b s).domain] [Nonempty (ChartIndex.cap c t).domain]
    (p q : affineDomain) (he : chartParam b s p=chartParam c t q) :
    let T := fderiv ℂ ((ChartIndex.cap c t).chart ∘ (ChartIndex.cap b s).chart.symm) p.val
    (∀ v w, chartForm t (T v) (T w)=chartForm s v w) ∧
      (∀ v, backgroundEnergy a S q (T v)=backgroundEnergy a S p v) := by
  let i := ChartIndex.cap b s
  let j := ChartIndex.cap c t
  have same : i.param p=j.param q := he
  have hx : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hsource : i.chart.symm p.val∈j.chart.source := by
    rw [i.chart_symm_param p,same]; exact j.param_mem_source q
  obtain ⟨hbc,_,hf⟩ := cap_chart_formula b c s t hx hsource
  have hval : (j.chart ∘ i.chart.symm) p.val=q.val := by
    rw [comp_apply,i.chart_symm_param p,same]
    exact j.chart_param q
  have hv : capChange s t p.val=q.val := hf.self_of_nhds.symm.trans hval
  have hd := hf.fderiv_eq (𝕜:=ℂ)
  have hn : s≠t → p.val.1≠0 := by
    intro h
    have ht : chartParam b s p∈chartSet b t := by
      rw [he,hbc]; exact param_mem _ _ _
    have z := overlap_slope b s t h (param_mem b s p) ht
    rwa [coordinates_param] at z
  obtain ⟨ha,hg⟩ := capChange_tensors a S s t hn
  rw [hv] at hg
  dsimp only
  rw [hd]
  exact ⟨ha,hg⟩

theorem atlas_area_compatible (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (he : i.param p=j.param q) (v w : C2) :
    j.areaForm (fderiv ℂ (j.chart ∘ i.chart.symm) p.val v) (fderiv ℂ (j.chart ∘ i.chart.symm) p.val w)=i.areaForm v w := by
  by_cases hi : i.flat p∈regular
  · exact (regular_tensors_change i j p q he hi).1 v w
  · have hj : j.flat q∉regular := by rwa [←j.blowdown_param,←he,i.blowdown_param]
    obtain ⟨b,s,ei⟩ := i.cap_of_singular p hi
    obtain ⟨c,t,ej⟩ := j.cap_of_singular q hj
    subst i
    subst j
    exact (cap_tensors_change 0 1 b c s t p q he).1 v w

theorem atlas_background_compatible (a : ℝ) {S : ℝ} (hS : 0<S) (hfit : 2*S<(coreRadius/2)^2)
    (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (he : i.param p=j.param q)
    (hi : i.param p∈i.active S) (hj : j.param q∈j.active S) (v : C2) :
    j.background a S q (fderiv ℂ (j.chart ∘ i.chart.symm) p.val v)=i.background a S p v := by
  by_cases h : i.param p∈exterior S
  · have hr := exterior_regular hS h
    rw [i.blowdown_param] at hr
    rw [i.background_on_exterior a hS hfit p h,j.background_on_exterior a hS hfit q (he ▸ h)]
    exact (regular_tensors_change i j p q he hr).2 v
  · cases i with
    | window => exact (h hi).elim
    | cap b s =>
      cases j with
      | window => exact (h (he.symm ▸ hj)).elim
      | cap c t => exact (cap_tensors_change a S b c s t p q he).2 v

end Ricci5.Kummer
