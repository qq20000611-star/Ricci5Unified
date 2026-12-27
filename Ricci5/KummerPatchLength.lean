import Ricci5.KummerSchauderApproximation
import Ricci5.KummerPatchUnweight
import Ricci5.FibreRoughBochner

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The squared Bochner quantity represents the squared physical length in
a whole neighbourhood of the chosen point. Each of the three coordinate
maps sends the neighbourhood filter exactly onto the surface filter. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness HodgeAffine Annular
namespace Physical
open FlatHodge hiding OneForm
namespace CutMetric.SchauderPatch

private theorem surface_map (i : ChartIndex) (φ : R → C2) (q : R) (p : i.domain)
    (eq : φ q = p.val) (h : Filter.map φ (𝓝 q) = 𝓝 p.val) :
    ∃ χ : R → Resolved, χ q = i.param p ∧ Filter.map χ (𝓝 q) = 𝓝 (i.param p) ∧
      ∀ᶠ x in 𝓝 q, ∃ z : i.domain, φ x = z.val ∧ χ x = i.param z := by
  let _ : Nonempty i.domain := ⟨p⟩
  have mem : p.val ∈ i.chart.symm.source := by
    rw [OpenPartialHomeomorph.symm_source,i.chart_target]
    exact p.property
  refine ⟨i.chart.symm ∘ φ,?_,?_,?_⟩
  · rw [Function.comp_apply,eq,i.chart_symm_param]
  · rw [← Filter.map_map,h,i.chart.symm.map_nhds_eq mem,i.chart_symm_param]
  · have lim : Tendsto φ (𝓝 q) (𝓝 p.val) := h.le
    filter_upwards [lim.eventually (i.domain_open.mem_nhds p.property)] with x hx
    exact ⟨⟨_,hx⟩,rfl,i.chart_symm_param ⟨_,hx⟩⟩

private theorem cap_map (P : BackgroundScale) (z : C2) :
    Filter.map (CapHodgeScale.linear P.a ∘ coord.symm) (𝓝 (coord z)) =
      𝓝 (CapHodgeScale.linear P.a z) := by
  have onto : Surjective (CapHodgeScale.linear P.a) := by
    rintro ⟨x,y⟩
    exact ⟨(x,(P.a^2)⁻¹ • y),Prod.ext rfl (smul_inv_smul₀ (pow_ne_zero 2 P.ha.ne') y)⟩
  rw [← Filter.map_map,coord.symm.map_nhds_eq,ContinuousLinearEquiv.symm_apply_apply]
  exact ((CapHodgeScale.linear P.a).isOpenMap onto).map_nhds_eq
    (CapHodgeScale.linear P.a).continuous.continuousAt

private theorem cone_map (i : Bool) {r : ℝ} (hr : 0 < r) (z : C2)
    (hl : lead i (r • z) ≠ 0) :
    Filter.map (encodeFlat i ∘ (fun v : C2 => r • v) ∘ coord.symm) (𝓝 (coord z)) =
      𝓝 (encodeFlat i (r • z)) := by
  have onto := encode_surjective i hl
  have inj := (LinearMap.injective_iff_surjective
    (f:=(fderiv ℂ (encodeFlat i) (r • z)).toLinearMap)).mpr onto
  let B := (LinearEquiv.ofBijective (fderiv ℂ (encodeFlat i) (r • z)).toLinearMap
    ⟨inj,onto⟩).toContinuousLinearEquiv
  have der : HasStrictFDerivAt (encodeFlat i) (B : C2 →L[ℂ] C2) (r • z) :=
    (encode_analytic i hl).hasStrictFDerivAt (by simp)
  have dil : Filter.map (fun v : C2 => r • v) (𝓝 z) = 𝓝 (r • z) :=
    (Homeomorph.smulOfNeZero r hr.ne').map_nhds_eq z
  rw [← Filter.map_map,← Filter.map_map,coord.symm.map_nhds_eq,
    ContinuousLinearEquiv.symm_apply_apply,dil]
  exact der.map_nhds_eq_of_equiv

private theorem flat_map (x : R) :
    Filter.map (coord.symm ∘ (fun z => z-x)) (𝓝 x) = 𝓝 0 := by
  have sub : Filter.map (fun z => z-x) (𝓝 x) = 𝓝 (x-x) :=
    (Homeomorph.subRight x).map_nhds_eq x
  rw [← Filter.map_map,sub,sub_self,coord.symm.map_nhds_eq,map_zero]

private theorem dual_map {A : SchauderPatch} {P : BackgroundScale} {y : Resolved} {δ : ℝ}
    (h : A.valid P y δ) (hd : 0 < δ) (ν : ℝ) (u : OneForm) :
    ∃ χ : R → Resolved, χ A.center = y ∧ Filter.map χ (𝓝 A.center) = 𝓝 y ∧
      ∀ᶠ x in 𝓝 A.center, Dilation.dualLength (A.metric P x) (A.read P ν u x) =
        A.scale P ^ ν * Physical.length P.energy u (χ x) := by
  have near : ∀ᶠ x in 𝓝 A.center, x ∈ A.domain P := by
    filter_upwards [closedBall_mem_nhds A.center hd] with x hx
    exact h.2.2 hx
  cases A with
  | cap b i z =>
    obtain ⟨q,site,eq,_⟩ := (show CapSite P y b i z from h.1)
    have e : (CapHodgeScale.linear P.a ∘ coord.symm) (coord z) = q.val := by
      rw [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,eq]
    obtain ⟨χ,atQ,onto,pars⟩ := surface_map (.cap b i) _ _ q e ((cap_map P z).trans (congrArg _ eq))
    change chartParam b i q = y at site
    subst y
    refine ⟨χ,atQ,onto,?_⟩
    filter_upwards [pars] with x hx
    obtain ⟨p,ep,eqp⟩ := hx
    have coordP : coord p.val = DiagonalChart.point (CapBlowup.stretch P.a) x := by
      rw [← ep,Function.comp_apply,CapBlowup.coord_dilate,ContinuousLinearEquiv.apply_symm_apply]
    rw [eqp,metric,read,scale,(CapBlowup.lengths P ν u b i (CapBlowup.background P) x).1]
    have val := (cap_represents P b i p).length_eq (cap_surj b i p) (cap_eval u b i p)
    rw [coordP] at val
    exact congrArg (P.a ^ ν * ·) val.symm
  | cone b i r z =>
    obtain ⟨hr,_,leadB,q,site,eq⟩ := (show ConeSite y b i r z from h.1.1)
    have hl : lead i (r • z) ≠ 0 := by
      rw [show lead i (r • z) = r • lead i z by cases i <;> rfl]
      exact smul_ne_zero hr.ne' (norm_pos_iff.mp (by linarith : 0<‖lead i z‖))
    have e : (encodeFlat i ∘ (fun v : C2 => r • v) ∘ coord.symm) (coord z) = q.val := by
      simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using eq
    obtain ⟨χ,atQ,onto,pars⟩ := surface_map (.cap b i) _ _ q e ((cone_map i hr z hl).trans (congrArg _ eq))
    subst y
    refine ⟨χ,atQ,onto,?_⟩
    filter_upwards [pars,near] with x hx hne
    obtain ⟨p,ep,eqp⟩ := hx
    have valid : lead i (r • coord.symm x) ≠ 0 := by
      rw [show lead i (r • coord.symm x) = r • lead i (coord.symm x) by cases i <;> rfl]
      exact smul_ne_zero hr.ne' hne.1
    have val := (cone_represents P b i p _ valid ep).length_eq (cone_surj b i p valid)
      (cone_eval u b i p valid ep)
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply] at val
    rw [eqp,metric,read,scale]
    change Dilation.dualLength (annulus P (Dilation.coord 0 r x))
      (fun j => r^ν * lifted u b (Dilation.coord 0 r x) j) = _
    rw [Dilation.dualLength_mul _ _ (Real.rpow_pos_of_pos hr ν).le,Dilation.coord,zero_add]
    exact congrArg (r ^ ν * ·) val.symm
  | flat a =>
    obtain ⟨ey,reg,hy⟩ := (show FlatSite P y (wrap a) from h.1)
    let q := Physical.center (wrap a) reg
    have e : (coord.symm ∘ (fun z => z-a)) a = q.val := by
      rw [Function.comp_apply,sub_self,map_zero]
      rfl
    obtain ⟨χ,atQ,onto,pars⟩ := surface_map (.window (wrap a)) _ _ q e (flat_map a)
    have site : windowParam (wrap a) q = y :=
      eq_of_regular_blowdown ((center_eq (wrap a) reg).symm ▸ reg) ((center_eq (wrap a) reg).trans ey)
    subst y
    have cont : Tendsto χ (𝓝 a) (𝓝 (windowParam (wrap a) q)) := onto.le
    refine ⟨χ,atQ,onto,?_⟩
    filter_upwards [pars,cont.eventually ((exterior_open _).mem_nhds hy)] with x hx ext
    obtain ⟨p,ep,eqp⟩ := hx
    rw [eqp] at ext ⊢
    have et : wrap a + periods p.val = wrap x := by
      rw [← ep,Function.comp_apply,show coord.symm (x-a) = complexCoordinates (x-a) from rfl,
        periods_complexCoordinates,← FlatHodge.wrap_add,add_sub_cancel]
    have ev (v : C2) : onCover u x ⬝ᵥ coord v =
        (u (windowParam (wrap a) p) (windowTangent (wrap a) p v)).re := by
      have d := torusCoeffs_translated u (wrap a) p.property
      rw [et] at d
      rw [onCover,onTorus,d,coeff_apply,representative_at u (.window (wrap a)) p,chart_eval]
      rfl
    rw [metric,read,scale,Real.one_rpow,one_mul,FlatCone.flatMetric,one_smul]
    exact ((outer_represents P (wrap a) p ext).length_eq (window_surj _ _) ev).symm

theorem valid.length_map {A : SchauderPatch} {P : BackgroundScale} {y : Resolved} {δ : ℝ}
    (h : A.valid P y δ) (hd : 0 < δ) (ν : ℝ) (u : OneForm) :
    ∃ χ : R → Resolved, χ A.center = y ∧ Filter.map χ (𝓝 A.center) = 𝓝 y ∧
      ∀ᶠ x in 𝓝 A.center,
        Bochner.pair (A.metric P) (A.read P ν u) (A.read P ν u) x =
          (A.scale P ^ ν)^2 * (Physical.length P.energy u (χ x))^2 := by
  obtain ⟨χ,atQ,onto,eq⟩ := dual_map h hd ν u
  refine ⟨χ,atQ,onto,?_⟩
  filter_upwards [eq,closedBall_mem_nhds A.center hd] with x hx hnear
  have nn := (h.regular hnear).at_point.inv.posSemidef.dotProduct_mulVec_nonneg (A.read P ν u x)
  rw [star_trivial] at nn
  rw [← mul_pow,← hx,Dilation.dualLength,Real.sq_sqrt nn,Bochner.pair,Bochner.contract_dot]

end CutMetric.SchauderPatch
end Physical
end Ricci5.Kummer.Concentration

