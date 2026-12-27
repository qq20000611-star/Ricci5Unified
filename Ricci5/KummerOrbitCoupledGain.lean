import Ricci5.KummerOrbitCoupledForced

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open QuatCalc
variable {o : C2} {r R ρ : ℝ} {P : C2 → CoupledRows} {U : C2 → ChartTriple} {κ : C2 → ℝ}

theorem triple_interior (hw : ∀ j, WeakPatch (closedBall o ρ) (fun x => U x j))
    (reg : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 2 P x)
    (ell : ∀ x ∈ closedBall o ρ, coupledNegative (P x))
    (src : TripleSource 1 (closedBall o ρ) P U)
    (hr : 0 < r) (lt : r < R) (le : R < ρ) (hk : ChartKernel κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      let W := smoothTriple ((closedBall o ρ).indicator U) (chartDilate κ t)
      ContDiff ℝ ∞ W ∧ (∀ x ∈ closedBall o R, ∀ j, extDeriv (fun z => W z j) x = 0) ∧
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ j,
        (∫ x in closedBall o r, ‖fderiv ℝ (fun z => W z j) x v‖^2 ∂windowHaar) ≤ C := by
  have compact := isCompact_closedBall o ρ
  let S := closedBall o ρ
  have sub : closedBall o R ⊆ S := closedBall_subset_closedBall le.le
  obtain ⟨D,dp,lip,bd⟩ := compact_derivative_bounds compact (convex_closedBall o ρ) reg
  have ct : ContinuousOn (tripleJet P) (closedBall o R) := fun x hx =>
    ((reg x (sub hx)).continuousAt.prodMk_nhds
      ((reg x (sub hx)).fderiv_right (m:=1) (by norm_num)).continuousAt).mono_left nhdsWithin_le_nhds
  have kn : ∀ z ∈ tripleJet P '' closedBall o R, coupledNegative z.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact ell x (sub hx)
  obtain ⟨J,jp,get⟩ := coupled_caccioppoli ((isCompact_closedBall _ _).image_of_continuousOn ct) kn o hr lt
  have cut := get P (mapsTo_image _ _) (fun x hx => (reg x (sub hx)).differentiableAt (by norm_num))
  have mem : MemLp U 2 (windowHaar.restrict S) := memLp_pi_iff.mpr fun j => (hw j).1
  let m := max 1 (∫ z, jetKernelCost κ z ∂windowHaar)
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let w := S.indicator U
  have mw : MemLp w 2 windowHaar :=
    (memLp_indicator_iff_restrict (f:=U) compact.measurableSet).mpr mem
  let _ : IsFiniteMeasure (windowHaar.restrict S) :=
    ⟨by simpa using compact.measure_lt_top (μ:=windowHaar)⟩
  have wi : Integrable w windowHaar :=
    (integrable_indicator_iff (f:=U) (μ:=windowHaar) compact.measurableSet).mpr
      (mem.integrable (by norm_num))
  have src' : TripleSource 1 S P w := by
    intro j
    obtain ⟨f,hf,cf,ef⟩ := src j
    refine ⟨f,hf,cf,fun y hy => ?_⟩
    dsimp only
    rw [show w y = U y from indicator_of_mem hy _]
    exact ef hy
  obtain ⟨f,G,mg,major,fe,fb⟩ := src'.envelope mw
  let K := (2*D+sourceConstant)^2+1
  have kp : 0 ≤ K := by unfold K; positivity
  have np : 0 ≤ ∫ x, G x ^ 2 ∂windowHaar := integral_nonneg fun _ => sq_nonneg _
  refine ⟨J*(K*(m^2 * ∫ x, G x ^ 2 ∂windowHaar)),by positivity,?_⟩
  filter_upwards [reflected_support_inside hk le o,self_mem_nhdsWithin] with t sup ht
  have tp : 0 < t := ht
  have kt := hk.dilate tp
  intro W
  have sm : ContDiff ℝ ∞ W := smoothTriple_regular wi.locallyIntegrable kt.smooth kt.compact
  have cl (x) (hx : x ∈ closedBall o R) : ∀ j, extDeriv (fun z => W z j) x = 0 :=
    fun j => by
      have e : (fun z => W z j) = smoothTwo (S.indicator (fun z => U z j)) (chartDilate κ t) := by
        unfold W
        rw [smoothTriple_row wi kt.smooth.continuous kt.compact]
        congr 1
        funext z
        by_cases h : z ∈ S <;> simp [w,h]
      rw [e]
      exact (hw j).smooth_closed compact kt.smooth kt.compact (sup x hx)
  refine ⟨sm,cl,?_⟩
  intro v hv j
  obtain ⟨ct,cp,nn⟩ := jetKernelCost_properties kt.smooth kt.compact
  have mass : (∫ z, jetKernelCost (chartDilate κ t) z ∂windowHaar) ≤ m :=
    (chartDilate_cost hk.smooth tp).le.trans (le_max_right _ _)
  obtain ⟨fi,young⟩ := chartMollify_young mg ct cp nn mass mp
  have z := cut W sm cl v hv _ (fi.const_mul K) (fun x => by positivity)
    (fun x hx => triple_forced_cost wi mw kt.smooth kt.compact dp lip
      (fun y hy => (reg y hy).differentiableAt (by norm_num)) bd mg major fe (sub hx) hv
      (sup x hx) (fb _ kt.smooth kt.compact x v hv)) j
  rw [integral_const_mul] at z
  exact z.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left young kp) jp.le)

theorem triple_distribution (hw : ∀ j, WeakPatch (closedBall o ρ) (fun x => U x j))
    (reg : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 2 P x)
    (ell : ∀ x ∈ closedBall o ρ, coupledNegative (P x))
    (src : TripleSource 1 (closedBall o ρ) P U) (hr : 0 < r) (lt : r < ρ)
    (j : Fin 3) (L : Two →L[ℝ] ℝ) :
    let f := fun x => L ((closedBall o ρ).indicator (fun z => U z j) x)
    MemLp f 2 windowHaar ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v : C2, ‖v‖ ≤ 1 →
      ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ closedBall o r →
      (∫ x, f x * fderiv ℝ φ x v ∂windowHaar)^2 ≤ C * ∫ x, φ x ^ 2 ∂windowHaar := by
  intro f
  have compact := isCompact_closedBall o ρ
  let w := (closedBall o ρ).indicator (fun z => U z j)
  have mw : MemLp w 2 windowHaar :=
    (memLp_indicator_iff_restrict (f:=fun z => U z j) compact.measurableSet).mpr (hw j).1
  let _ : IsFiniteMeasure (windowHaar.restrict (closedBall o ρ)) :=
    ⟨by simpa using compact.measure_lt_top (μ:=windowHaar)⟩
  have wi : Integrable w windowHaar :=
    (integrable_indicator_iff (f:=fun z => U z j) (μ:=windowHaar) compact.measurableSet).mpr
      ((hw j).1.integrable (by norm_num))
  obtain ⟨κ,hk⟩ := chartKernel_exists
  obtain ⟨C,cp,bd⟩ := triple_interior hw reg ell src hr (show r < (r+ρ)/2 by linarith) (by linarith) hk
  refine ⟨L.lipschitzWith.comp_memLp (map_zero L) mw,‖L‖^2 * C,by positivity,?_⟩
  intro v hv φ hs hc sub
  have lim := chart_pair_tendsto (L.integrable_comp wi) hk
    ((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=v)))
    (hc.fderiv_apply ℝ v)
  apply le_of_tendsto (lim.pow 2)
  filter_upwards [bd,self_mem_nhdsWithin] with t ht tp
  have kt := hk.dilate (show 0 < t from tp)
  let a := (closedBall o ρ).indicator U
  have ai : Integrable a windowHaar :=
    (integrable_indicator_iff (f:=U) (μ:=windowHaar) compact.measurableSet).mpr
      ((show MemLp U 2 (windowHaar.restrict (closedBall o ρ)) from
        memLp_pi_iff.mpr fun k => (hw k).1).integrable (by norm_num))
  have row : smoothTwo w (chartDilate κ t) = (fun x => smoothTriple a (chartDilate κ t) x j) := by
    rw [smoothTriple_row ai kt.smooth.continuous kt.compact]
    congr 1
    funext x
    by_cases h : x ∈ closedBall o ρ <;> simp [w,a,h]
  have e := smooth_distribution_bd (contDiff_pi.mp ht.1 j) (isCompact_closedBall o r) hs hc sub L v
  rw [←smoothTwo_component wi kt.smooth kt.compact L,row]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht.2.2 v hv j) (sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _))

theorem triple_order_one (hw : ∀ j, WeakPatch (closedBall o ρ) (fun x => U x j))
    (reg : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 2 P x)
    (ell : ∀ x ∈ closedBall o ρ, coupledNegative (P x))
    (src : TripleSource 1 (closedBall o ρ) P U) :
    ∀ j, InteriorOrder 1 o ρ (fun z => U z j) := by
  intro j r hr L
  let R := (r+ρ)/2
  have lt : r < R := by unfold R;linarith [hr.2]
  have le : R < ρ := by unfold R;linarith [hr.2]
  let χ : ContDiffBump o := ⟨r,R,hr.1,lt⟩
  let f := fun x => L ((closedBall o ρ).indicator (fun z => U z j) x)
  obtain ⟨hf,C,cp,bd⟩ := triple_distribution hw reg ell src (hr.1.trans lt) le j L
  have supp : tsupport (χ : C2 → ℝ) ⊆ closedBall o R := χ.tsupport_eq.subset
  have cc : HasCompactSupport (χ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have order := cutoff_chart_order hf cp bd χ.contDiff cc supp (fun x => by
    rw [abs_of_nonneg χ.nonneg];exact χ.le_one)
  refine ⟨(χ : C2 → ℝ)*f,order,cc.mul_right,?_⟩
  intro x hx
  rw [Pi.mul_apply,χ.one_of_mem_closedBall hx,one_mul]
  unfold f
  rw [indicator_of_mem (closedBall_subset_closedBall hr.2.le hx)]


end Ricci5.Kummer.Forms.IndependentMarking
