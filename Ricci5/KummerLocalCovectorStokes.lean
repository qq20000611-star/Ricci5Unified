import Ricci5.KummerRealCovectorWedge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Localization of the real covector Stokes identity on one active chart. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)

def cutCov (f : Resolved → ℝ) (a : RealCovector) : RealCovector := fun y => f y • a y

theorem cutCov_eval (f : Resolved → ℝ) (a : RealCovector) (i : ChartIndex)
    [Nonempty i.domain] (x : C2) :
    covChart (cutCov f a) i x = f (i.chart.symm x) • covChart a i x := by
  by_cases h : x ∈ i.domain
  · let p : i.domain := ⟨x,h⟩
    rw [show i.chart.symm x = i.param p from i.chart_symm_param p]
    simp only [covChart,dite_eq_left h,cutCov]
    rfl
  simp [covChart,h]

theorem cutCov_smooth {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    {a : RealCovector} (ha : SmoothCovector a) : SmoothCovector (cutCov f a) := by
  intro y F
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  rw [show covChart (cutCov f a) F.index = fun x => inCoordinates F f x • covChart a F.index x
    from funext (cutCov_eval f a F.index)]
  exact (smooth_inCoordinates hf F).smul (ha F)

theorem zero_dOne {a : One C2 ℝ} {x : C2} (h : a =ᶠ[𝓝 x] 0) : dOne a x = 0 := by
  rw [(dOne_germ h).eq_of_nhds]
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,dOne_apply (α:=(0 : One C2 ℝ)) (x:=x) (differentiableAt_const _)]
  simp

def ChartCancellation (B : WedgeTest) : Prop :=
  ∀ {y : Resolved} (F : SurfaceFrame y) {b : One C2 ℝ}, ContDiff ℝ ∞ b → HasCompactSupport b →
    tsupport b ⊆ F.chart.target →
      (∫ x, formPfCross (dOne b x) (B F.index x) ∂windowHaar) = 0

theorem marked_cancellation (M : IndependentMarking) (e : ℍ) : ChartCancellation (M.markedTest e) :=
  fun F _ sm cs _ => (M.field_stokes e F.index windowHaar sm cs).2

theorem testMoment_cut_zero (M : IndependentMarking) (e : WedgeTest) (a : RealCovector)
    {f : Resolved → ℝ} {y : Resolved} (hy : y ∉ tsupport f) :
    M.testMoment (cutCov f a) e y = 0 := by
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have h : covChart (cutCov f a) F.index =ᶠ[𝓝 F.parameter.val] 0 := by
    have eq : f =ᶠ[𝓝 (F.chart.symm F.parameter.val)] 0 := by
      rw [frame_inverse_parameter]; exact notMem_tsupport_iff_eventuallyEq.mp hy
    filter_upwards [(F.chart.symm.continuousAt (frame_parameter_mem_target F)).tendsto.eventually eq]
      with x hx
    rw [cutCov_eval,show f (F.index.chart.symm x) = 0 from hx,zero_smul,Pi.zero_apply]
  change testCoordinate _ _ F.index F.parameter.val = 0
  rw [testCoordinate,zero_dOne h]
  simp [formPfCross,formPf,pf]

theorem localized_covChart {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    {a : RealCovector} (ha : SmoothCovector a) {y : Resolved} (F : SurfaceFrame y)
    (hs : tsupport f ⊆ F.chart.source) :
    let b := covChart (cutCov f a) F.index
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ F.chart '' tsupport f := by
  intro b
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have hc := (isClosed_tsupport f).isCompact.image_of_continuousOn (F.chart.continuousOn.mono hs)
  have sub : tsupport b ⊆ F.chart '' tsupport f := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    by_cases h : x ∈ F.index.domain
    · have ht : x ∈ F.chart.target := F.index.chart_target.symm ▸ h
      refine ⟨F.chart.symm x,?_,F.chart.right_inv ht⟩
      by_contra no
      apply hx
      unfold b
      rw [cutCov_eval,show f (F.index.chart.symm x) = 0 from image_eq_zero_of_notMem_tsupport no,zero_smul]
    exact (hx (by simp [b,covChart,h])).elim
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport _) sub,sub⟩
  intro x
  by_cases h : x ∈ F.index.domain
  · exact cutCov_smooth hf ha (F.index.atParam ⟨x,h⟩)
  have no : x ∉ tsupport b := by
    intro hx
    obtain ⟨z,hz,rfl⟩ := sub hx
    apply h
    exact F.index.chart_target ▸ (F.chart.map_source (hs hz))
  exact (contDiffAt_const (c := (0 : C2 →L[ℝ] ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp no)


theorem integral_cut_test (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : WedgeTest} (he : M.RegularTest e) (hz : ChartCancellation e)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    {y : Resolved} (F : SurfaceFrame y)
    (hs : tsupport f ⊆ F.chart.source ∩ F.index.active M.atlas.S) :
    (∫ z, M.testMoment (cutCov f a) e z ∂flatMeasure) = 0 := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let b := covChart (cutCov f a) F.index
  let W := testCoordinate (cutCov f a) e F.index
  obtain ⟨sm,cs,sub⟩ := localized_covChart hf ha F (hs.trans inter_subset_left)
  have off (x : C2) (hx : x ∉ F.chart '' tsupport f) : W x = 0 := by
    have h : x ∉ tsupport b := fun h => hx (sub h)
    have z := zero_dOne (notMem_tsupport_iff_eventuallyEq.mp h)
    unfold b at z
    simp only [W,testCoordinate,z]
    simp [formPfCross,formPf,pf]
  have total : (∫ x, W x ∂windowHaar) = 0 := by
    unfold W testCoordinate
    rw [integral_div,hz F sm cs (sub.trans (image_subset_iff.mpr (F.chart.mapsTo.mono_left (hs.trans inter_subset_left)))),zero_div]
  have hs' (z) (hz : z ∉ F.index.chart.source) : M.testMoment (cutCov f a) e z = 0 :=
    M.testMoment_cut_zero e a (fun h => hz (hs h).1)
  rw [flat_chart_integral F.index (M.testMoment_continuous (cutCov_smooth hf ha) he).measurable hs']
  suffices eq : (∫ x in F.chart.target, M.testMoment (cutCov f a) e (F.chart.symm x) ∂windowHaar)
      = ∫ x, W x ∂windowHaar from
    (congrArg (fun r : ℝ => 2 * Complex.normSq F.index.areaCoefficient * r) (eq.trans total)).trans (mul_zero _)
  have outside (x) (hx : x ∉ F.chart.target) : W x = 0 := by
    apply off
    rintro ⟨z,hz,rfl⟩
    exact hx (F.chart.map_source (hs hz).1)
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  apply setIntegral_congr_fun F.chart.open_target.measurableSet
  intro x hx
  by_cases h : x ∈ F.chart '' tsupport f
  · obtain ⟨z,hz,rfl⟩ := h
    obtain ⟨p,hp⟩ := F.index.source_rep (hs hz).1
    let G : SurfaceFrame z := ⟨F.index,p,hp⟩
    have eq : F.chart z = G.parameter.val := G.value
    dsimp only
    rw [F.chart.left_inv (hs hz).1,M.testMoment_frame (cutCov_smooth hf ha) he G (hs hz).2,eq]
  have hn : F.chart.symm x ∉ tsupport f := fun a => h ⟨_,a,F.chart.right_inv hx⟩
  exact (M.testMoment_cut_zero e a hn).trans (off x h).symm

theorem wedgeMoment_cut_zero (M : IndependentMarking) (e : ℍ) (a : RealCovector)
    {f : Resolved → ℝ} {y : Resolved} (hy : y ∉ tsupport f) :
    M.wedgeMoment (cutCov f a) e y = 0 :=
  M.testMoment_cut_zero (M.markedTest e) a hy

theorem integral_cut_wedge (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : ℍ} (he : e.re = 0) {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    {y : Resolved} (F : SurfaceFrame y)
    (hs : tsupport f ⊆ F.chart.source ∩ F.index.active M.atlas.S) :
    (∫ z, M.wedgeMoment (cutCov f a) e z ∂flatMeasure) = 0 :=
  M.integral_cut_test ha (M.marked_regular he) (M.marked_cancellation e) hf F hs

end Ricci5.Kummer.Forms.IndependentMarking
