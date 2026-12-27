import Ricci5.KummerSchauderCover
import Ricci5.KummerTranslatedWindows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The oriented flat lift of a covector agrees with the translated
torus reading. The same identity holds throughout a valid cone ball. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem torusCoeffs_encode (u : OneForm) (b : Tip) (i : Bool) {p : C2}
    (hl : lead i p ≠ 0) (hd : encodeFlat i p ∈ affineDomain) :
    torusCoeffs u (halfPeriod b + periods p) = inLift u b i p := by
  let t := halfPeriod b + periods p
  let q : affineDomain := ⟨_, hd⟩
  have down : blowdown (chartParam b i q) = quotientPoint t := flatParam_encode b i p hl
  have reg : quotientPoint t ∈ regular := by
    rw [← down, regular_iff_normal_ne_zero]
    exact pow_ne_zero 2 hl
  let f : windowDomain t := ⟨0, window_origin reg⟩
  let J := ChartIndex.window t
  let K := ChartIndex.cap b i
  let _ : Nonempty J.domain := ⟨f⟩
  let _ : Nonempty K.domain := ⟨q⟩
  let y := windowParam t f
  have hit : chartParam b i q = y :=
    eq_of_regular_blowdown (down.symm ▸ reg) (down.trans (center_eq t reg).symm)
  let F : SurfaceFrame y := J.atParam f
  let G : SurfaceFrame y := ⟨K, q, hit⟩
  have germ : (K.chart ∘ J.chart.symm) =ᶠ[𝓝 (0:C2)] fun d => encodeFlat i (p+d) := by
    have tr : Tendsto (fun d : C2 => p+d) (𝓝 0) (𝓝 p) := by
      simpa only [Pi.add_apply, id_eq, add_zero] using!
        ((continuous_const (y:=p)).add continuous_id).tendsto (0:C2)
    have lc : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
    filter_upwards [J.domain_open.mem_nhds f.property,
      tr.eventually (lc.continuousAt.eventually_ne hl),
      tr.eventually ((encode_analytic i hl).continuousAt.eventually (affineDomain_open.mem_nhds hd))]
      with d hj nz hk
    let a : J.domain := ⟨d,hj⟩
    let c : K.domain := ⟨_,hk⟩
    have same : J.param a = K.param c := by
      apply eq_of_regular_blowdown (x:=J.param a) (window_regular t a)
      change quotientPoint ((halfPeriod b + periods p) + periods d) = flatParam b i (encodeFlat i (p+d))
      rw [flatParam_encode b i _ nz, map_add, add_assoc]
    change K.chart (J.chart.symm a.val) = c.val
    rw [J.chart_symm_param, same, K.chart_param]
  have de : fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val = fderiv ℂ (encodeFlat i) p := by
    have sm := ((encode_analytic i hl).differentiableAt (by simp)).hasFDerivAt
    have add : HasFDerivAt (fun d : C2 => p+d) (ContinuousLinearMap.id ℂ C2) 0 :=
      (hasFDerivAt_id (𝕜:=ℂ) (0:C2)).const_add p
    have enc : HasFDerivAt (encodeFlat i) (fderiv ℂ (encodeFlat i) p) (p+0) := by
      rwa [add_zero]
    exact (germ.fderiv_eq (𝕜:=ℂ)).trans (enc.comp 0 add).fderiv
  have pair (v : C2) : covPair (torusCoeffs u t) v = covPair (inLift u b i p) v := by
    have e := chart_change F G (u y) v
    rw [de, ← representative_frame u G, ← representative_frame u F] at e
    rw [inLift, coefficients_eval, ContinuousLinearMap.comp_apply, covMap_apply]
    exact e.symm
  exact Prod.ext (by simpa [covPair] using pair (1,0)) (by simpa [covPair] using pair (0,1))

theorem cone_read_torus {P : BackgroundScale} {y : Resolved} {δ r : ℝ}
    {b : Tip} {i : Bool} {z : C2}
    (valid : (SchauderPatch.cone b i r z).valid P y δ) {x : E}
    (hx : x ∈ closedBall (coord z) δ) (ν : ℝ) (u : OneForm) :
    (SchauderPatch.cone b i r z).read P ν u x =
      r^ν • onTorus u (halfPeriod b + wrap (r • x)) := by
  have inside := valid.2.2 hx
  have hr : 0 < r := valid.1.1.1
  let p := coord.symm (r • x)
  have hl : lead i p ≠ 0 := by
    rw [show lead i p = r • lead i (coord.symm x) by unfold p; rw [map_smul]; cases i <;> rfl]
    exact smul_ne_zero hr.ne' inside.1
  have hd : encodeFlat i p ∈ affineDomain := by
    change radiusSq _ < _
    rw [(encode_pullbacks _ hl).1, ← mass_coord, show coord p = _ from coord.apply_symm_apply _]
    exact inside.2
  have e : lifted u b (r • x) = onTorus u (halfPeriod b + wrap (r • x)) := by
    have eq := lifted_at u b i hl hd
    rw [show coord p = _ from coord.apply_symm_apply _, ← torusCoeffs_encode u b i hl hd,
      show periods p = wrap (r • x) from periods_complexCoordinates _] at eq
    exact eq
  change r^ν • lifted u b (0 + r • x) = _
  rw [zero_add, e]

end Ricci5.Kummer.RealGeometry
