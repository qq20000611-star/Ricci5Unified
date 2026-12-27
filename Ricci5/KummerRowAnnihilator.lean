import Ricci5.KummerAdjointStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

open private pf_smoothAt from Ricci5.KummerGlobalMongeDensity

theorem testMoment_smooth (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : WedgeTest} (he : M.RegularTest e) : ScalarSmoothOnK3 (M.testMoment a e) := by
  intro y
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have sa := dOne_smoothAt (ha F)
  have sb : ContDiffAt ℝ ∞ (e F.index) F.parameter.val := he.smooth F
  have sm : ContDiffAt ℝ ∞ (testCoordinate a e F.index) (F.chart y) := by
    rw [F.value]
    exact (((pf_smoothAt (sa.add sb)).sub (pf_smoothAt sa)).sub (pf_smoothAt sb)).div_const _
  have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  apply (sm.contMDiffAt.comp y hc).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source,
    (F.index.active_open _).mem_nhds (M.atlas.frame_active y)] with z hz ht
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  rw [M.testMoment_frame ha he G ht,comp_apply,show F.chart z = G.parameter.val from G.value]

theorem paired_smooth (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (i : Fin 3) : ScalarSmoothOnK3 (fun y => M.pairedDerivative a y i) :=
  M.testMoment_smooth ha (M.marked_regular (e:=component i) rfl)

theorem jacobian_product (M : IndependentMarking) {f χ g : Resolved → ℝ}
    (hf : ScalarSmoothOnK3 f) (hc : ScalarSmoothOnK3 χ) (hg : ScalarSmoothOnK3 g)
    (i : Fin 3) (y : Resolved) :
    M.jacobianRow (f*χ) g i y = f y * M.jacobianRow χ g i y + χ y * M.jacobianRow f g i y := by
  let F := M.atlas.frame y
  have eq : chartTest M.atlas (f*χ) y =
      f y • chartTest M.atlas χ y + χ y • chartTest M.atlas f y := by
    change fderiv ℝ (inCoordinates F f * inCoordinates F χ) F.parameter.val = _
    rw [fderiv_mul ((smooth_inCoordinates hf F).differentiableAt (by simp))
      ((smooth_inCoordinates hc F).differentiableAt (by simp))]
    simp only [inCoordinates,comp_apply,frame_inverse_parameter,chartTest,F]
  rw [M.jacobian_formula (hf.mul hc) hg,M.jacobian_formula hc hg,M.jacobian_formula hf hg,
    eq,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,add_div,mul_div_assoc,mul_div_assoc]

def rowTest (M : IndependentMarking) (f : RowFunctions) (g : Resolved → ℝ) (y : Resolved) :=
  ∑ i, M.jacobianRow (f i) g i y

def AnnihilatesRows (M : IndependentMarking) (f : RowFunctions) : Prop :=
  ∀ a : RealCovector, SmoothCovector a →
    (∫ y, ∑ i, f i y * M.pairedDerivative a y i ∂flatMeasure) = 0

theorem rowTest_smooth (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) {g : Resolved → ℝ} (hg : ScalarSmoothOnK3 g) :
    ScalarSmoothOnK3 (M.rowTest f g) := by
  have h (i) : ScalarSmoothOnK3 (M.jacobianRow (f i) g i) :=
    M.paired_smooth (cutCov_smooth (hf i) (scalarDifferential_smooth _ hg)) i
  unfold rowTest
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem rowTest_zero (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) (ha : M.AnnihilatesRows f)
    {g : Resolved → ℝ} (hg : ScalarSmoothOnK3 g) : M.rowTest f g = 0 := by
  let χ := M.rowTest f g
  have hc : ScalarSmoothOnK3 χ := M.rowTest_smooth hf hg
  let v (i : Fin 3) := M.jacobianRow (f i*χ) g i
  let w (y : Resolved) := ∑ i, f i y * M.jacobianRow χ g i y
  have id (y : Resolved) : (∑ i, v i y) = w y + χ y * χ y := by
    change _ = _ + χ y * ∑ i, M.jacobianRow (f i) g i y
    rw [Finset.mul_sum]
    unfold w
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => M.jacobian_product (hf i) hc hg i y)
  have vi (i) : Integrable (v i) flatMeasure :=
    (M.jacobian_stokes ((hf i).mul hc) hg i).1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have vz (i) : (∫ y, v i y ∂flatMeasure) = 0 := (M.jacobian_stokes ((hf i).mul hc) hg i).2
  have wz : (∫ y, w y ∂flatMeasure) = 0 :=
    ha _ (cutCov_smooth hc (scalarDifferential_smooth _ hg))
  have wc : Continuous w := continuous_finsetSum Finset.univ fun i _ =>
    (hf i).continuous.mul (M.jacobian_stokes hc hg i).1
  have cc : Continuous (fun y => χ y * χ y) := hc.continuous.mul hc.continuous
  have ci := cc.integrable_of_hasCompactSupport (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have zero : (∫ y, χ y * χ y ∂flatMeasure) = 0 := by
    have e := integral_congr_ae (μ:=flatMeasure) (Eventually.of_forall id)
    rw [integral_finsetSum _ (fun i _ => vi i),integral_add
      (wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ci,wz,zero_add] at e
    simpa only [vz,Finset.sum_const_zero] using e.symm
  have ae := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (χ y)) ci).mp zero
  have e := Measure.eq_of_ae_eq ae cc continuous_const
  funext y
  exact mul_self_eq_zero.mp (congrFun e y)
end Ricci5.Kummer.Forms.IndependentMarking
