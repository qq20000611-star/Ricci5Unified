import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShiftWindow

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The shifted flux vanishes off the exact, unglued model regions, including the full transition to the exterior. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open MovingDisk

theorem flux_local_zero (M : IndependentMarking) {f : Resolved → ℝ} (β : SmoothPotentialTriple)
    {y : Resolved} (he : f =ᶠ[𝓝 y] fun _ => 0) : M.tripleFlux f β y = 0 := by
  let F := M.atlas.frame y
  have hsym := F.chart.symm.continuousAt (frame_parameter_mem_target F)
  have tend : Tendsto F.chart.symm (𝓝 F.parameter.val) (𝓝 y) := by
    simpa only [ContinuousAt,frame_inverse_parameter] using hsym
  have e := (he.comp_tendsto tend).fderiv_eq (𝕜:=ℝ)
  have dz : fderiv ℝ (inCoordinates F f) F.parameter.val = 0 := by
    simpa [inCoordinates,comp_def] using e
  have zs (v : C2 →L[ℝ] ℝ) : simpleTwo 0 v = 0 := by
    ext w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw,simpleTwo_eval]
    simp
  apply Finset.sum_eq_zero
  intro i _
  unfold cutEnergyFlux
  dsimp only
  dsimp only [F] at dz
  rw [dz,zs]
  simp [formPfCross,formPf,pf]

theorem shifted_flux_level {k A R : ℝ} (hk : 0 < k) (ha : 0 < A) (hr : 0 < R)
    {M : IndependentMarking} {β : SmoothPotentialTriple} {y : Resolved}
    (hn : M.tripleFlux (shiftedCut k A R) β y ≠ 0) : fourth A y ≤ k*R^4 := by
  by_contra! h
  apply hn
  apply flux_local_zero
  filter_upwards [continuousAt_const.eventually_lt (fourth_continuous A).continuousAt h] with z hz
  exact shifted_zero hk ha hr hz.le

theorem small_sublevel_charts (k : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ R ∈ Ioo (0:ℝ) t, ∀ (A : ℝ) (y : Resolved),
      fourth A y ≤ k*R^4 → ∃ (b : Tip) (side : Bool) (x : affineDomain), chartParam b side x = y := by
  let S := (coreRadius/4)^2
  have fit : 2*S < (coreRadius/2)^2 := by unfold S; core_bound
  obtain ⟨l,_,lp,_,bounds⟩ := outer_fourth_bounds (S:=S) (by unfold S; core_bound)
  have ct : Continuous (fun R : ℝ => k*R^4) := continuous_const.mul (continuous_id.pow 4)
  have ev : ∀ᶠ R in 𝓝 (0:ℝ), k*R^4 < l :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa using lp)
  obtain ⟨t,tp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨t,tp,?_⟩
  intro R hr A y hy
  have small : k*R^4 < l := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2))
  obtain ⟨b,hb⟩ : ∃ b, y ∈ closedCore S b := by
    by_contra! no
    have h : fourth 0 y ≤ fourth A y :=
      add_le_add (by simp; positivity : (0:ℝ)^4 ≤ A^4) le_rfl
    exact (hy.trans_lt small).not_ge ((bounds (a:=0) le_rfl zero_le_one y no).1.trans h)
  have hs := hb.1.trans_lt (by norm_num [gateRadius] : gateRadius/2 < gateRadius)
  have hd := (hb.2.trans_lt fit).trans (by core_bound : (coreRadius/2)^2 < coreRadius^2)
  have mem : y ∈ capOpen b := charts_cover_core b y hs hd
  obtain ⟨side,hy'⟩ : ∃ side, y ∈ chartSet b side := by
    rcases mem with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  exact ⟨b,side,affineChart b side ⟨y,hy'⟩,
    congrArg Subtype.val ((affineChart b side).symm_apply_apply ⟨y,hy'⟩)⟩

theorem exact_core_of_level {A k R : ℝ} (ha : 0 < A) (P : BackgroundScale)
    (fit : k*R^4 ≤ P.S^2) (b : Tip) (side : Bool) (x : affineDomain)
    (h : fourth A (chartParam b side x) ≤ k*R^4) :
    radiusSq x.val < P.S ∧
    Radial.momentum P.a P.S (radiusSq x.val) = Real.sqrt ((radiusSq x.val)^2+P.a^4) ∧
    Radial.density P.a P.S (radiusSq x.val) = 1 := by
  rw [fourth_chart] at h
  have lt : radiusSq x.val < P.S := by
    by_contra! le
    linarith only [pow_pos ha 4, h, fit, pow_le_pow_left₀ P.hS.le le 2]
  exact ⟨lt,Radial.inner_model _ P.hS lt⟩

end Ricci5.Kummer.Forms.IndependentMarking
