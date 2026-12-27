import Ricci5.KummerRoughSite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The original cap charts, their punctured double cover, and the
translated torus windows are all real local parametrizations.  The
metric and form identifications hold on neighbourhoods of the sites,
so they can be differentiated there. -/
noncomputable section
open Set Filter Topology Function Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine Annular
open FlatHodge hiding OneForm

private theorem encode_deriv (i : Bool) {x : R} (h : lead i (coord.symm x) ≠ 0) (v : R) :
    fderiv ℝ (encodeFlat i ∘ coord.symm) x v =
      fderiv ℂ (encodeFlat i) (coord.symm x) (coord.symm v) := by
  have d := (encode_analytic i h).differentiableAt (by simp)
  rw [fderiv_comp x (d.restrictScalars ℝ) coord.symm.differentiableAt,
    d.fderiv_restrictScalars ℝ,coord.symm.hasFDerivAt.fderiv]
  rfl

private theorem translate_deriv (x y v : R) :
    fderiv ℝ (fun z => coord.symm (z-x)) y v = coord.symm v := by
  have h := (coord.symm.hasFDerivAt (x := y-x)).comp y
    ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x)
  exact congrArg (fun a : R →L[ℝ] C2 => a v) h.fderiv

private theorem window_site (P : BackgroundScale) (x : R)
    (reg : quotientPoint (wrap x) ∈ regular)
    (ext : windowParam (wrap x) (center (wrap x) reg) ∈ exterior P.S) :
    ∀ᶠ y in 𝓝 x, ∃ q : windowDomain (wrap x),
      coord.symm (y-x) = q.val ∧ windowParam (wrap x) q ∈ exterior P.S := by
  let U := windowParam (wrap x) ⁻¹' exterior P.S
  have op : IsOpen ((↑) '' U : Set C2) :=
    (windowDomain_open _).isOpenMap_subtype_val U
      ((exterior_open _).preimage (windowParam_embedding _).continuous)
  have mem : coord.symm (x-x) ∈ ((↑) '' U : Set C2) := by
    rw [sub_self,map_zero]
    exact ⟨center (wrap x) reg,ext,rfl⟩
  filter_upwards [(op.preimage (coord.symm.continuous.comp
    (continuous_id.sub continuous_const))).mem_nhds mem] with y hy
  obtain ⟨q,hq,e⟩ := hy
  exact ⟨q,e.symm,hq⟩

private theorem window_pair (u : OneForm) (x y : R) (q : windowDomain (wrap x))
    (eq : coord.symm (y-x) = q.val) (v : C2) :
    onCover u y ⬝ᵥ coord v =
      (u (windowParam (wrap x) q) (windowTangent (wrap x) q v)).re := by
  have e : wrap x + periods q.val = wrap y := by
    rw [← eq,show coord.symm (y-x) = complexCoordinates (y-x) from rfl,
      periods_complexCoordinates,← FlatHodge.wrap_add,add_sub_cancel]
  have d := torusCoeffs_translated u (wrap x) q.property
  rw [e] at d
  rw [onCover,onTorus,d,coeff_apply,representative_at u (.window (wrap x)) q,chart_eval]
  rfl

private theorem cap_deriv (x : R) (v : C2) :
    fderiv ℝ coord.symm x (coord v) = v := by
  rw [coord.symm.hasFDerivAt.fderiv]
  exact coord.symm_apply_apply _

def capSite (P : BackgroundScale) (b : Tip) (i : Bool) (q : affineDomain) :
    RoughSite P (CapBlowup.background P) (fun u => CapBlowup.original u b i) (coord q.val) where
  index := .cap b i
  param := coord.symm
  smooth := Eventually.of_forall fun _ => coord.symm.contDiff.contDiffAt
  bij := by
    rw [coord.symm.hasFDerivAt.fderiv]
    exact coord.symm.bijective
  data := by
    have h : coord.symm (coord q.val) ∈ affineDomain := by
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact q.property
    filter_upwards [(affineDomain_open.preimage coord.symm.continuous).mem_nhds h] with y hy
    let p : affineDomain := ⟨coord.symm y,hy⟩
    refine ⟨p,rfl,?_,?_⟩
    · have H := cap_represents P b i p
      rw [show coord p.val = y from coord.apply_symm_apply _] at H
      simp only [cap_deriv]
      exact H
    · intro u v
      have H := cap_eval u b i p v
      rw [show coord p.val = y from coord.apply_symm_apply _] at H
      rw [cap_deriv]
      exact H

private theorem cone_deriv (i : Bool) {x : R} (h : lead i (coord.symm x) ≠ 0) (v : C2) :
    fderiv ℝ (encodeFlat i ∘ coord.symm) x (coord v) =
      fderiv ℂ (encodeFlat i) (coord.symm x) v := by
  rw [encode_deriv i h, ContinuousLinearEquiv.symm_apply_apply]

private def coneSiteAt (P : BackgroundScale) (b : Tip) (i : Bool) (x : R)
    (hl : lead i (coord.symm x) ≠ 0) (hr : Hopf.mass x < coreRadius^2) :
    RoughSite P (annulus P) (fun u => lifted u b) x := by
  have lc : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
  have near := (isOpen_ne_fun (lc.comp coord.symm.continuous) continuous_const).mem_nhds hl
  refine ⟨.cap b i,encodeFlat i ∘ coord.symm,?_,?_,?_⟩
  · filter_upwards [near] with y hy
    exact ((((encode_analytic i hy).restrict_scalars ℝ).comp y
      coord.symm.contDiff.contDiffAt)).of_le le_top
  · have sur := encode_surjective i hl
    have inj := (LinearMap.injective_iff_surjective
      (f:=(fderiv ℂ (encodeFlat i) (coord.symm x)).toLinearMap)).mpr sur
    have h : fderiv ℝ (encodeFlat i ∘ coord.symm) x =
        ((fderiv ℂ (encodeFlat i) (coord.symm x)).restrictScalars ℝ).comp
          coord.symm.toContinuousLinearMap := ContinuousLinearMap.ext (encode_deriv i hl)
    rw [h]
    exact (show Bijective (fderiv ℂ (encodeFlat i) (coord.symm x)) from ⟨inj,sur⟩).comp
      coord.symm.bijective
  · have rad : flatNorm (coord.symm x) < coreRadius^2 := by
      rw [← mass_coord,ContinuousLinearEquiv.apply_symm_apply]
      exact hr
    filter_upwards [near,
      (isOpen_lt (flatNorm_continuous.comp coord.symm.continuous) continuous_const).mem_nhds rad]
      with y hy yr
    have dom : encodeFlat i (coord.symm y) ∈ affineDomain := by
      change radiusSq _ < coreRadius^2
      rw [(encode_pullbacks i hy).1]
      exact yr
    let p : affineDomain := ⟨_,dom⟩
    refine ⟨p,rfl,?_,?_⟩
    · have H := cone_represents P b i p (coord.symm y) hy rfl
      rw [ContinuousLinearEquiv.apply_symm_apply] at H
      simp only [cone_deriv i hy]
      exact H
    · intro u v
      have H := cone_eval u b i p (p:=coord.symm y) hy rfl v
      rw [ContinuousLinearEquiv.apply_symm_apply] at H
      rw [cone_deriv i hy]
      exact H

def coneSite (P : BackgroundScale) (b : Tip) (x : R)
    (hx : x ≠ 0) (hr : Hopf.mass x < coreRadius^2) :
    RoughSite P (annulus P) (fun u => lifted u b) x :=
  coneSiteAt P b (side (coord.symm x)) x
    (side_valid (fun e => hx (coord.symm.injective (e.trans (map_zero _).symm)))) hr

def outerSite (P : BackgroundScale) (x : R) (reg : quotientPoint (wrap x) ∈ regular)
    (ext : windowParam (wrap x) (center (wrap x) reg) ∈ exterior P.S) :
    RoughSite P (FlatCone.flatMetric 1) onCover x where
  index := .window (wrap x)
  param := fun y => coord.symm (y-x)
  smooth := Eventually.of_forall fun y =>
    coord.symm.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
  bij := by
    have e : fderiv ℝ (fun z => coord.symm (z-x)) x =
        coord.symm.toContinuousLinearMap := ContinuousLinearMap.ext (translate_deriv x x)
    rw [e]
    exact coord.symm.bijective
  data := by
    filter_upwards [window_site P x reg ext] with y hy
    obtain ⟨p,hp,he⟩ := hy
    refine ⟨p,hp,?_,?_⟩
    · simp only [translate_deriv,ContinuousLinearEquiv.symm_apply_apply,
        FlatCone.flatMetric,one_smul]
      exact outer_represents P (wrap x) p he
    · intro u v
      rw [translate_deriv,ContinuousLinearEquiv.symm_apply_apply]
      exact window_pair u x y p hp v

end Ricci5.Kummer.RealGeometry
