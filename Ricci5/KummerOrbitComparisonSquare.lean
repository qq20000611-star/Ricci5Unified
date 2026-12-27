import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCapKernel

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


open Hopf

def comparisonKernel {M : IndependentMarking} {b : Tip} (hs : (M.tip b).scale.S < modeShell) :
    CapKernel where
  W s := M.comparisonTest b (.cap b s)
  S := modeShell
  fit := by unfold modeShell; core_bound
  closed s := ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (fixedTest_reg (collar_admissible hs) b (.cap b s) x).1,
    funext fun x => (fixedTest_reg (collar_admissible hs) b (.cap b s) x).2⟩
  exceptional_exterior s := fun h => comparison_outer hs s h
  seed_affine_regular := by
    intro s x hx hw v w
    have h := collar_admissible hs
    simp only [comparisonTest,fixedTest,ite_true]
    rw [fixedMode_rate h,fixedMode_rate h,
      ((affineChange_analytic hx).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    congr 2
    exact funext fun a => (fixedCap_affine _ _ _ _ _ hx hw v w).symm

theorem comparison_support (M : IndependentMarking) (b : Tip) :
    ∀ᵐ y ∂flatMeasure, y ∉ chartSet b false → M.collarAtlas.atFrame (M.comparisonTest b) y = 0 := by
  let i := ChartIndex.cap b true
  let : Nonempty i.domain := ⟨boltParameter 0⟩
  let s : Set C2 := affineDomain ∩ {x | x.1 = 0}
  have ms : MeasurableSet s := affineDomain_open.measurableSet.inter
    (isClosed_eq continuous_fst continuous_const).measurableSet
  have sub : s ⊆ i.chart.target := by rw [i.chart_target]; exact inter_subset_left
  have hn : windowHaar s = 0 := by
    apply measure_mono_null _ (ae_iff.mp axes_null)
    intro x hx he
    exact he.1 hx.2
  have hn' : flatMeasure (i.chart.symm '' s) = 0 := by
    rw [flat_chart_measure i ms sub,hn,mul_zero]
  have e : ∀ᵐ y ∂flatMeasure, y ∉ i.chart.symm '' s := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hn'
  filter_upwards [e] with y hy
  intro hh
  suffices ∀ F : SurfaceFrame y, M.comparisonTest b F.index F.parameter.val = 0 from
    this (M.collarAtlas.atlas.frame y)
  rintro ⟨j,p,rfl⟩
  cases j with
  | window w => rfl
  | cap c t =>
    by_cases a : c = b
    · subst c
      cases t
      · exact (hh (param_mem b false p)).elim
      · have z : p.val.1 = 0 := by by_contra n; exact hh (north_of_south b p n)
        exact (hy ⟨p.val,⟨p.property,z⟩,i.chart_symm_param p⟩).elim
    · simp [comparisonTest,fixedTest,a]


theorem comparison_integral {M : IndependentMarking} {b : Tip}
    (hS : (M.tip b).scale.S < modeShell) (X : Resolved → Two) (U : C2 → Two)
    (hi : Integrable (M.collarAtlas.modePairing X (M.collarAtlas.atFrame (M.comparisonTest b))) flatMeasure)
    (hm : ∀ p : affineDomain, M.collarAtlas.modePairing X (M.collarAtlas.atFrame (M.comparisonTest b)) (chartParam b false p) =
      (comparisonKernel hS).capDensity false U p.val / (2 * Complex.normSq (ChartIndex.cap b false).areaCoefficient)) :
    (∫ y, M.collarAtlas.modePairing X (M.collarAtlas.atFrame (M.comparisonTest b)) y ∂flatMeasure) =
      ∫ x, (comparisonKernel hS).capDensity false U x ∂windowHaar := by
  let i := ChartIndex.cap b false
  let : Nonempty i.domain := ⟨boltParameter 0⟩
  let F := M.collarAtlas.modePairing X (M.collarAtlas.atFrame (M.comparisonTest b))
  have hs : ∀ᵐ y ∂flatMeasure, y ∉ i.chart.source → F y = 0 := by
    filter_upwards [M.comparison_support b] with y hy
    intro h
    have n : y ∉ chartSet b false := by
      intro a
      let p := affineChart b false ⟨y,a⟩
      have e : chartParam b false p = y := congrArg Subtype.val ((affineChart b false).left_inv ⟨y,a⟩)
      exact h (SurfaceFrame.in_source (⟨i,p,e⟩ : SurfaceFrame y))
    simp [F,modePairing,framePair,hy n,cross_zero_right]
  have ht : ∀ x, x ∉ i.chart.target → (comparisonKernel hS).capDensity false U x = 0 := by
    intro x hx
    rw [i.chart_target] at hx
    have k : 2*modeShell < radiusSq x := lt_of_not_ge fun h => hx ((comparisonKernel hS).seed_core h)
    rw [CapKernel.capDensity,(comparisonKernel hS).exceptional_exterior false k,cross_zero_right]
  have h : Integrable F (flatMeasure.restrict i.chart.source) := hi.restrict
  rw [flat_chart_restrict,integrable_smul_measure (chart_weight_pos i) (by finiteness)] at h
  have a : AEMeasurable i.chart.symm (windowHaar.restrict i.chart.target) := i.chart.continuousOn_symm.aemeasurable i.chart.open_target.measurableSet
  change (∫ y, F y ∂flatMeasure) = _
  rw [←setIntegral_eq_integral_of_ae_compl_eq_zero hs,flat_chart_restrict,
    integral_smul_measure,integral_map a h.aestronglyMeasurable,ENNReal.toReal_mul,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),smul_eq_mul,
    ←integral_const_mul,←setIntegral_eq_integral_of_forall_compl_eq_zero ht]
  apply setIntegral_congr_fun i.chart.open_target.measurableSet
  intro x hx
  rw [i.chart_target] at hx
  let p : affineDomain := ⟨x,hx⟩
  change _ * F (i.chart.symm p.val) = _
  rw [i.chart_symm_param p]
  exact (congrArg ((2 * Complex.normSq i.areaCoefficient) * ·) (hm p)).trans
    (mul_div_cancel₀ _ (area_nonzero i))


variable {M : IndependentMarking} {b : Tip}

theorem comparison_dual_raw (hs : (M.tip b).scale.S < modeShell)
    {B : WedgeTest} (h : M.collarAtlas.ClosedProbe B) :
    M.collarAtlas.representsPair (M.collarAtlas.atFrame B) (M.collarAtlas.atFrame (M.comparisonTest b))
      ((comparisonKernel hs).fibreFactor false * ∫ z, restrictionDensity B b false z) := by
  have i := (h.1.pair_continuous (comparison_probe hs).1).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  refine ⟨i,?_⟩
  rw [comparison_integral hs _ (B (.cap b false)) i
    (fun p => h.1.pair_frame (comparison_probe hs).1 ((ChartIndex.cap b false).atParam p) trivial)]
  exact ((comparisonKernel hs).exceptional_local_dual false (h.1.north b)
    (fun x hx => h.local_closed (.cap b false) ⟨x,hx⟩) (fun x hx => h.local_closed (.cap b true) ⟨x,hx⟩)).2

theorem comparison_factor (hs : (M.tip b).scale.S < modeShell) :
    (comparisonKernel hs).fibreFactor false = -1/2 := by
  have h : M.collarAtlas.ClosedProbe (M.collarAtlas.exceptionalSeed b) :=
    ⟨M.collarAtlas.exceptional_regular b,fun F => congrFun (M.collarAtlas.exceptional_closed b _).2 _⟩
  have p := (comparison_dual_raw hs h).2
  have q := (comparison_pair hs b).2
  simp only [(M.collarAtlas.exceptional_period b b false).2,ite_true,mul_one] at p
  simp only [ite_true] at q
  rw [←p,←q]
  exact integral_congr_ae (Eventually.of_forall fun y => framePair_swap _ _ _)

theorem comparison_dual (hs : (M.tip b).scale.S < modeShell)
    {B : WedgeTest} (h : M.collarAtlas.ClosedProbe B) :
    M.collarAtlas.representsPair (M.collarAtlas.atFrame B) (M.collarAtlas.atFrame (M.comparisonTest b))
      ((-1/2) * ∫ z, restrictionDensity B b false z) := by
  rw [←comparison_factor hs]
  exact comparison_dual_raw hs h

theorem comparison_intersection (hs : (M.tip b).scale.S < modeShell) {c : Tip}
    (hc : (M.tip c).scale.S < modeShell) :
    M.collarAtlas.representsPair (M.collarAtlas.atFrame (M.comparisonTest b))
      (M.collarAtlas.atFrame (M.comparisonTest c)) (if c = b then -1/2 else 0) := by
  have i := comparison_dual hc (comparison_probe hs)
  unfold comparisonTest at *
  rw [(fixedTest_period (collar_admissible hs) b c false).2] at i
  split <;> simp_all only [ite_true,ite_false,mul_one,mul_zero]

theorem comparison_square (hs : (M.tip b).scale.S < modeShell) :
    M.collarAtlas.representsPair (M.collarAtlas.atFrame (M.comparisonTest b))
      (M.collarAtlas.atFrame (M.comparisonTest b)) (-1/2) := by
  simpa only [ite_true] using comparison_intersection hs hs

end Ricci5.Kummer.Forms.IndependentMarking
