import Ricci5.KummerOrbitExceptionalGlobalCap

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


open QuatCalc
open private coeff coeff_eval curlEntry derivAxis from Ricci5.KummerExactWedgeIntegral

def ClosedProbe (M : IndependentMarking) (B : WedgeTest) : Prop :=
  M.RegularTest B ∧ ∀ {y : Resolved} (F : SurfaceFrame y), extDeriv (B F.index) F.parameter.val = 0

variable {M : IndependentMarking} {B : WedgeTest}

theorem ClosedProbe.local_closed (h : M.ClosedProbe B) (i : ChartIndex) (p : i.domain) :
    Mode.ClosedTwoAt (B i) p.val :=
  ⟨(h.1.smooth (i.atParam p)).of_le (by simp), h.2 (i.atParam p)⟩

theorem ClosedProbe.cancellation (h : M.ClosedProbe B) : ChartCancellation B := by
  intro y F a ha ca sub
  let S := tsupport a
  let U := B F.index
  have hk : IsCompact S := ca.isCompact
  have hu (x : C2) (hx : x ∈ S) : Mode.ClosedTwoAt U x := by
    let i := F.index
    let : Nonempty i.domain := ⟨F.parameter⟩
    have e : x ∈ i.chart.target := sub hx
    rw [i.chart_target] at e
    exact h.local_closed i ⟨x,e⟩
  have hs (i : Fin 4) : ContDiff ℝ ∞ (coeff a i) := ha.clm_apply contDiff_const
  have cs (i : Fin 4) : tsupport (coeff a i) ⊆ S := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport a
    exact fun e => hx (by simp [coeff,e])
  let R := fun (i j k l : Fin 4) (x : C2) =>
    alt U x (oriented k) (oriented l) * fderiv ℝ (coeff a i) x (oriented j)
  have ir (i j k l) : IntegrableOn (R i j k l) S windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    exact (((entry_regular (hu x hx).1 _ _).continuousAt).mul
      (((hs i).fderiv_right (m:=1) (by simp)).continuous.continuousAt.clm_apply
        continuousAt_const)).continuousWithinAt
  let C := fun (i j k l : Fin 4) (x : C2) => R i j k l x - R i k j l x + R i l j k x
  have ic (i j k l) : IntegrableOn (C i j k l) S windowHaar :=
    ((ir i j k l).sub (ir i k j l)).add (ir i l j k)
  have z (i j k l) : (∫ x in S, C i j k l x ∂windowHaar) = 0 := by
    change (∫ x in S, ((R i j k l - R i k j l) + R i l j k) x ∂windowHaar) = 0
    rw [integral_add' ((ir i j k l).sub (ir i k j l)) (ir i l j k),
      integral_sub' (ir i j k l) (ir i k j l)]
    exact distribution_closed_of_classical hk hu _ (hs i) (cs i) _ _ _
  have out : ∀ x, x ∉ S → formPfCross (dOne a x) (B F.index x) = 0 := by
    intro x hx
    have e : a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have q : dOne a x = 0 := by
      ext v
      rw [show v = ![v 0,v 1] by funext i;fin_cases i <;> rfl,
        dOne_apply (ha.differentiable (by simp) x),e.fderiv_eq]
      simp
    rw [q,cross_commute,cross_zero_right]
  have eq (x : C2) : formPfCross (dOne a x) (B F.index x) =
      C 1 0 2 3 x - C 0 1 2 3 x + C 3 0 1 2 x - C 2 0 1 3 x := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,coeff_eval ha,
      C,R,alt,U,twoEvaluation_apply,curlEntry,derivAxis]
    ring
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero out]
  simp_rw [eq]
  change (∫ x in S, (C 1 0 2 3 - C 0 1 2 3 + C 3 0 1 2 - C 2 0 1 3) x ∂windowHaar) = 0
  rw [integral_sub' (((ic 1 0 2 3).sub (ic 0 1 2 3)).add (ic 3 0 1 2)) (ic 2 0 1 3),
    integral_add' ((ic 1 0 2 3).sub (ic 0 1 2 3)) (ic 3 0 1 2),
    integral_sub' (ic 1 0 2 3) (ic 0 1 2 3),z,z,z,z]
  norm_num


theorem ClosedProbe.stokes (h : M.ClosedProbe B) (v : RealCovector) (hv : SmoothCovector v) :
    M.weakOrthogonal (M.atFrame B) (exactTest v) := by
  have e : M.modePairing (M.atFrame B) (M.atFrame (exactTest v)) = M.testMoment v B := by
    funext y
    rw [modePairing,framePair_swap]
    rfl
  change M.vanishingPair (M.atFrame B) (M.atFrame (exactTest v))
  unfold vanishingPair
  rw [e]
  exact ⟨(M.testMoment_continuous hv h.1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), M.integral_testMoment hv h.1 h.cancellation⟩

theorem RegularTest.pair_frame {C : WedgeTest} (h : M.RegularTest B) (k : M.RegularTest C)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    M.modePairing (M.atFrame B) (M.atFrame C) y =
      framePair F (B F.index F.parameter.val) (C F.index F.parameter.val) := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have e := cross_transform (T:=T) (h.natural F G hf hg) (k.natural F G hf hg)
  symm
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [e,area_jacobian F G]
  change _ = formPfCross (B G.index G.parameter.val) (C G.index G.parameter.val) * _
  unfold T
  ring

theorem RegularTest.pair_continuous {C : WedgeTest} (h : M.RegularTest B) (k : M.RegularTest C) :
    Continuous (M.modePairing (M.atFrame B) (M.atFrame C)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let F := M.atlas.frame y
  let i := F.index
  let : Nonempty i.domain := ⟨F.parameter⟩
  have hy : y ∈ i.chart.source := F.in_source
  have ha : y ∈ i.active M.atlas.S := M.atlas.frame_active y
  have ct {U : WedgeTest} (hu : M.RegularTest U) : ContinuousAt (fun z => U i (i.chart z)) y := by
    have a : ContinuousAt (U i) (F.chart y) := by rw [F.value];exact (hu.smooth F).continuousAt
    exact a.comp (i.chart.continuousAt hy)
  have t : ContinuousAt (fun z => formPfCross (B i (i.chart z)) (C i (i.chart z)) /
      (2 * Complex.normSq i.areaCoefficient)) y :=
    (cross_continuous.continuousAt.comp ((ct h).prodMk_nhds (ct k))).div_const _
  apply t.congr_of_eventuallyEq
  filter_upwards [i.chart.open_source.mem_nhds hy,(i.active_open M.atlas.S).mem_nhds ha] with z hz a
  obtain ⟨p,rfl⟩ := i.source_rep hz
  rw [h.pair_frame k (i.atParam p) a,i.chart_param]
  rfl

theorem ClosedProbe.seed_dual (h : M.ClosedProbe B) (b : Tip) :
    M.representsPair (M.atFrame B) (M.seedField b)
      ((-1/2) * ∫ z, restrictionDensity B b false z) := by
  have i := (h.1.pair_continuous (M.exceptional_regular b)).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  refine ⟨i,?_⟩
  rw [M.north_integral b _ (B (.cap b false)) i
    (fun p => h.1.pair_frame (M.exceptional_regular b) ((ChartIndex.cap b false).atParam p) trivial),
    ←M.fibreFactor_eq b]
  exact (M.exceptional_local_dual b false (h.1.north b)
    (fun x hx => h.local_closed (.cap b false) ⟨x,hx⟩) (fun x hx => h.local_closed (.cap b true) ⟨x,hx⟩)).2

end Ricci5.Kummer.Forms.IndependentMarking
