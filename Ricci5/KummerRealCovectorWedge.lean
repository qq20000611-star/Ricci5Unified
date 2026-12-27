import Ricci5.KummerFlatChartMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exterior derivative of an actual real covector and its mixed wedge
with the independent triple in the canonical density. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open private complex_det_area from Ricci5.KummerMarkingJacobian
open private pf_transform pf_smoothAt from Ricci5.KummerGlobalMongeDensity

abbrev RealCovector := (y : Resolved) → TangentSpace realModel y →L[ℝ] ℝ

open Classical in
def covChart (a : RealCovector) (i : ChartIndex) : One C2 ℝ := fun x =>
  if h : x ∈ i.domain then
    let p : i.domain := ⟨x,h⟩
    (a (i.param p)).comp (realFrame (i.atParam p)).symm.toContinuousLinearMap
  else 0

def SmoothCovector (a : RealCovector) : Prop :=
  ∀ {y : Resolved} (F : SurfaceFrame y), ContDiffAt ℝ ∞ (covChart a F.index) F.parameter.val

theorem covChart_eval (a : RealCovector) {y : Resolved} (F : SurfaceFrame y) (v : C2) :
    covChart a F.index F.parameter.val v = a y ((realFrame F).symm v) := by
  obtain ⟨i,p,rfl⟩ := F
  simp only [covChart,dite_eq_left p.property]
  rfl

theorem covChart_pull (a : RealCovector) {y : Resolved} (F G : SurfaceFrame y) :
    covChart a F.index =ᶠ[𝓝 F.parameter.val]
      pullOne (G.chart ∘ F.chart.symm) (covChart a G.index) := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let : Nonempty G.index.domain := ⟨G.parameter⟩
  have hg : F.chart.symm F.parameter.val ∈ G.chart.source := by
    rw [frame_inverse_parameter]; exact G.in_source
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property,
    (F.chart.symm.continuousAt (frame_parameter_mem_target F)).preimage_mem_nhds
      (G.chart.open_source.mem_nhds hg)] with x hx hy
  let p : F.index.domain := ⟨x,hx⟩
  let H := F.index.atParam p
  have he : F.chart.symm x = F.index.param p := F.index.chart_symm_param p
  have hj : F.index.param p ∈ G.chart.source := he ▸ (show F.chart.symm x ∈ G.chart.source from hy)
  obtain ⟨q,hq⟩ := G.index.source_rep hj
  let J : SurfaceFrame (F.index.param p) := ⟨G.index,q,hq⟩
  apply ContinuousLinearMap.ext
  intro v
  change covChart a H.index H.parameter.val v =
    covChart a J.index ((J.chart ∘ H.chart.symm) H.parameter.val)
      (fderiv ℝ (J.chart ∘ H.chart.symm) H.parameter.val v)
  rw [transition_value H J,covChart_eval a H,covChart_eval a J,
    ((chart_change_hol H J).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  have h := realFrame_change H J ((realFrame H).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact congrArg (a _) (by apply (realFrame J).injective; rw [ContinuousLinearEquiv.apply_symm_apply]; exact h)

theorem covDerivative_change {a : RealCovector} (ha : SmoothCovector a)
    {y : Resolved} (F G : SurfaceFrame y) (u v : C2) :
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    dOne (covChart a F.index) F.parameter.val ![u,v] =
      dOne (covChart a G.index) G.parameter.val ![T u,T v] := by
  have h := ha G
  rw [←transition_value F G] at h
  rw [(dOne_germ (covChart_pull a F G)).eq_of_nhds,
    dOne_pull (((chart_change_hol F G).restrict_scalars ℝ).of_le le_top) h, transition_value F G]

theorem area_jacobian {y : Resolved} (F G : SurfaceFrame y) :
    Complex.normSq F.index.areaCoefficient =
      (fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val).toLinearMap.det *
        Complex.normSq G.index.areaCoefficient := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let : Nonempty G.index.domain := ⟨G.parameter⟩
  let D := fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val
  have e : F.index.param F.parameter = G.index.param G.parameter := by
    obtain ⟨i,p,hi⟩ := F
    obtain ⟨j,q,hj⟩ := G
    exact hi.trans hj.symm
  have h := atlas_area_compatible F.index G.index F.parameter G.parameter e (1,0) (0,1)
  rw [ChartIndex.area_formula,ChartIndex.area_formula,show area (1,0) (0,1)=1 by simp [area],mul_one] at h
  rw [((chart_change_hol F G).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  change _ = (D.toLinearMap.restrictScalars ℝ).det * _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,complex_det_area,mul_comm,←map_mul]
  exact congrArg Complex.normSq h.symm


theorem field_change_real (M : IndependentMarking) {e : ℍ} (he : e.re = 0)
    {y : Resolved} (F G : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (hg : y ∈ G.index.active M.atlas.S) (u v : C2) :
    let D := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    bundled (M.field e F.index) F.parameter.val ![u,v] =
      bundled (M.field e G.index) G.parameter.val ![D u,D v] := by
  intro D
  have hl (i : ChartIndex) (x) : LocallyExact (M.field e i) x :=
    (M.tip (index i)).field_exact e i x
  rw [bundled_apply (hl _ _),bundled_apply (hl _ _)]
  unfold D
  rw [((chart_change_hol F G).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  exact (@transform _ M e he F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩ F.parameter G.parameter
    (F.at_point.trans G.at_point.symm) (F.at_point.symm ▸ hf) (G.at_point.symm ▸ hg) u v).symm

theorem cross_transform {A B U V : Two} {T : C2 →L[ℝ] C2}
    (ha : ∀ u v, A ![u,v]=U ![T u,T v]) (hb : ∀ u v, B ![u,v]=V ![T u,T v]) :
    formPfCross A B = T.toLinearMap.det * formPfCross U V := by
  have h (u v) : (A+B) ![u,v]=(U+V) ![T u,T v] := by
    simp only [ContinuousAlternatingMap.add_apply,ha,hb]
  rw [formPfCross,formPfCross,pf_transform h,pf_transform ha,pf_transform hb]
  ring

abbrev WedgeTest := ChartIndex → C2 → Two

structure RegularTest (M : IndependentMarking) (B : WedgeTest) : Prop where
  smooth : ∀ {y : Resolved} (F : SurfaceFrame y), ContDiffAt ℝ ∞ (B F.index) F.parameter.val
  natural : ∀ {y : Resolved} (F G : SurfaceFrame y),
    y ∈ F.index.active M.atlas.S → y ∈ G.index.active M.atlas.S → ∀ u v : C2,
    let D := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    B F.index F.parameter.val ![u,v] = B G.index G.parameter.val ![D u,D v]

def markedTest (M : IndependentMarking) (e : ℍ) : WedgeTest := fun i => bundled (M.field e i)

theorem marked_regular (M : IndependentMarking) {e : ℍ} (he : e.re = 0) :
    M.RegularTest (M.markedTest e) where
  smooth F := ((M.tip (index F.index)).field_exact e F.index F.parameter.val).smooth
  natural := M.field_change_real he

def exactTest (a : RealCovector) : WedgeTest := fun i => dOne (covChart a i)

theorem exact_regular (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a) :
    M.RegularTest (exactTest a) where
  smooth F := dOne_smoothAt (ha F)
  natural F G _ _ := covDerivative_change ha F G

def testCoordinate (a : RealCovector) (e : WedgeTest)
    (i : ChartIndex) (x : C2) :=
  formPfCross (dOne (covChart a i) x) (e i x) /
    (2 * Complex.normSq i.areaCoefficient)

def testMoment (M : IndependentMarking) (a : RealCovector) (e : WedgeTest) (y : Resolved) :=
  let F := M.atlas.frame y
  testCoordinate a e F.index F.parameter.val

theorem area_nonzero (i : ChartIndex) : 2 * Complex.normSq i.areaCoefficient ≠ 0 := by
  cases i with
  | window => norm_num [ChartIndex.areaCoefficient]
  | cap b s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]

theorem testMoment_frame (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : WedgeTest} (he : M.RegularTest e) {y : Resolved} (G : SurfaceFrame y)
    (hg : y ∈ G.index.active M.atlas.S) :
    M.testMoment a e y = testCoordinate a e G.index G.parameter.val := by
  let F := M.atlas.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have h := cross_transform (T:=T) (covDerivative_change ha F G)
    (he.natural F G (M.atlas.frame_active y) hg)
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [h,area_jacobian F G]
  unfold T
  ring

theorem testMoment_continuous (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : WedgeTest} (he : M.RegularTest e) : Continuous (M.testMoment a e) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have sa := dOne_smoothAt (ha F)
  have sb : ContDiffAt ℝ ∞ (e F.index) F.parameter.val := he.smooth F
  have sm : ContinuousAt (testCoordinate a e F.index) (F.chart y) := by
    rw [F.value]
    exact (((pf_smoothAt (sa.add sb)).sub (pf_smoothAt sa)).sub (pf_smoothAt sb)).continuousAt.div_const _
  apply (sm.comp (F.chart.continuousAt F.in_source)).congr
  filter_upwards [F.chart.open_source.mem_nhds F.in_source,
    (F.index.active_open _).mem_nhds (M.atlas.frame_active y)] with z hz ht
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  have h : F.chart z = G.parameter.val := G.value
  rw [M.testMoment_frame ha he G ht,comp_apply,h]

def wedgeCoordinate (M : IndependentMarking) (a : RealCovector) (e : ℍ)
    (i : ChartIndex) (x : C2) :=
  testCoordinate a (markedTest M e) i x

def wedgeMoment (M : IndependentMarking) (a : RealCovector) (e : ℍ) (y : Resolved) :=
  let F := M.atlas.frame y
  M.wedgeCoordinate a e F.index F.parameter.val

theorem wedgeMoment_frame (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : ℍ} (he : e.re = 0) {y : Resolved} (G : SurfaceFrame y)
    (hg : y ∈ G.index.active M.atlas.S) :
    M.wedgeMoment a e y = M.wedgeCoordinate a e G.index G.parameter.val :=
  M.testMoment_frame ha (M.marked_regular he) G hg

theorem wedgeMoment_continuous (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : ℍ} (he : e.re = 0) : Continuous (M.wedgeMoment a e) :=
  M.testMoment_continuous ha (M.marked_regular he)

end Ricci5.Kummer.Forms.IndependentMarking
