import Ricci5.KummerOrbitExceptionalLocalDual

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
theorem south_of_north (b : Tip) (p : affineDomain) (hp : p.val.1 ≠ 0) :
    chartParam b false p ∈ chartSet b true := by
  have h := param_mem b false p
  refine ⟨h.1,h.2.1,?_⟩
  have e := (chart_reconstruct b false _ h).2.2.1
  rw [coordinates_param] at e
  rw [← e]
  change 0 < 1 - ((1-Complex.normSq p.val.1)/(1+Complex.normSq p.val.1))
  have pos := Complex.normSq_pos.mpr hp
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))

theorem RegularTest.north {M : IndependentMarking} {B : WedgeTest} (a : M.RegularTest B)
    (b : Tip) : CapCompatible (B (.cap b false)) (B (.cap b true)) := by
  intro p hn hp v w
  let f : affineDomain := ⟨p,hp⟩
  let y := chartParam b false f
  have h := south_of_north b f hn
  let g := affineChart b true ⟨y,h⟩
  have hg : chartParam b true g = y := congrArg Subtype.val ((affineChart b true).left_inv ⟨y,h⟩)
  let i := ChartIndex.cap b false
  let j := ChartIndex.cap b true
  let F : SurfaceFrame y := i.atParam f
  let G : SurfaceFrame y := ⟨j,g,hg⟩
  let : Nonempty i.domain := ⟨f⟩
  let : Nonempty j.domain := ⟨g⟩
  have hx : p ∈ i.chart.target := i.chart_target.symm ▸ hp
  have hy : i.chart.symm p ∈ j.chart.source := by
    rw [i.chart_symm_param f]
    exact G.in_source
  have eq : (G.chart ∘ F.chart.symm) =ᶠ[𝓝 p] affineChange :=
    (cap_chart_formula b b false true hx hy).2.2
  have eg : G.parameter.val = affineChange p := by
    rw [←G.value,←eq.self_of_nhds,Function.comp_apply,show F.chart.symm p = y from frame_inverse_parameter F]
  have n := a.natural F G trivial trivial v w
  change B i p ![v,w] = B G.index G.parameter.val
    ![fderiv ℝ (G.chart ∘ F.chart.symm) p v,fderiv ℝ (G.chart ∘ F.chart.symm) p w] at n
  rw [eg,eq.fderiv_eq (𝕜:=ℝ)] at n
  exact n

theorem north_support (M : IndependentMarking) (b : Tip) :
    ∀ᵐ y ∂flatMeasure, y ∉ chartSet b false → M.seedField b y = 0 := by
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
  suffices ∀ F : SurfaceFrame y, M.exceptionalSeed b F.index F.parameter.val = 0 from
    this (M.atlas.frame y)
  rintro ⟨j,p,rfl⟩
  cases j with
  | window w => exact M.exceptional_window b w _
  | cap c t =>
    by_cases a : c = b
    · subst c
      cases t
      · exact (hh (param_mem b false p)).elim
      · have z : p.val.1 = 0 := by by_contra n; exact hh (north_of_south b p n)
        exact (hy ⟨p.val,⟨p.property,z⟩,i.chart_symm_param p⟩).elim
    · exact M.exceptional_other a t _


theorem north_integral (M : IndependentMarking) (b : Tip) (X : Resolved → Two) (U : C2 → Two)
    (hi : Integrable (M.modePairing X (M.seedField b)) flatMeasure)
    (hm : ∀ p : affineDomain, M.modePairing X (M.seedField b) (chartParam b false p) =
      M.capDensity b false U p.val / (2 * Complex.normSq (ChartIndex.cap b false).areaCoefficient)) :
    (∫ y, M.modePairing X (M.seedField b) y ∂flatMeasure) =
      ∫ x, M.capDensity b false U x ∂windowHaar := by
  let i := ChartIndex.cap b false
  let : Nonempty i.domain := ⟨boltParameter 0⟩
  let F := M.modePairing X (M.seedField b)
  have hs : ∀ᵐ y ∂flatMeasure, y ∉ i.chart.source → F y = 0 := by
    filter_upwards [M.north_support b] with y hy
    intro h
    have n : y ∉ chartSet b false := by
      intro a
      let p := affineChart b false ⟨y,a⟩
      have e : chartParam b false p = y := congrArg Subtype.val ((affineChart b false).left_inv ⟨y,a⟩)
      exact h (SurfaceFrame.in_source (⟨i,p,e⟩ : SurfaceFrame y))
    simp [F,modePairing,framePair,hy n,cross_zero_right]
  have ht : ∀ x, x ∉ i.chart.target → M.capDensity b false U x = 0 := by
    intro x hx
    rw [i.chart_target] at hx
    have k : 2*(M.tip b).scale.S < radiusSq x := lt_of_not_ge fun h => hx (M.seed_core b h)
    rw [capDensity,M.exceptional_exterior b false k,cross_zero_right]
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

theorem fibreFactor_eq (M : IndependentMarking) (b : Tip) : M.fibreFactor b = -1/2 := by
  have c (s : Bool) (x : C2) (_ : radiusSq x < coreRadius^2) :
      Mode.ClosedTwoAt (M.exceptionalSeed b (.cap b s)) x :=
    ⟨((M.exceptional_closed b _).1.of_le (by simp)).contDiffAt,
      congrFun (M.exceptional_closed b _).2 x⟩
  have h := (M.exceptional_local_dual b false ((M.exceptional_regular b).north b) (c false) (c true)).2
  have p : (∫ z, boltTrace (M.exceptionalSeed b (.cap b false)) z) = 1 := by
    exact (M.exceptional_period b b false).2.trans (by simp)
  rw [p,mul_one] at h
  rw [←h,←M.seedIntersection_diagonal b]
  symm
  apply M.north_integral b (M.seedField b) _ ((M.seedSquare_continuous b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  intro p
  exact M.seedSquare_frame b ((ChartIndex.cap b false).atParam p) trivial

end Ricci5.Kummer.Forms.IndependentMarking
