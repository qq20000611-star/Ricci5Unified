import Ricci5.KummerHarmonicJet
import Ricci5.KummerExactWedgeIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Stokes cancellation against the independently marked background.
The primitive of the background may change from point to point. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open private derivAxis coeff coeff_eval deriv_smooth wedgeThree three_smooth from Ricci5.KummerExactWedgeIntegral
local notation "∞" => (⊤ : ℕ∞)

theorem dOne_germ {a b : One C2 ℝ} {x : C2} (h : a =ᶠ[𝓝 x] b) :
    dOne a =ᶠ[𝓝 x] dOne b := by
  have t : asOne a =ᶠ[𝓝 x] asOne b := h.mono fun y hy => by simp only [asOne,hy]
  exact (eventually_eventually_nhds.mpr t).mono fun _ hy => Filter.EventuallyEq.extDeriv_eq hy

theorem smooth_local_primitive {B : PairField C2} {x : C2} (h : LocallyExact B x) :
    ∃ b : One C2 ℝ, ContDiff ℝ ∞ b ∧ bundled B =ᶠ[𝓝 x] dOne b := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨U,hu,op,hx⟩ := _root_.mem_nhds_iff.mp ha
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,C2)
    op.isClosed_compl (isClosed_singleton (x:=x))
    (disjoint_left.mpr fun z hn hz => hn ((mem_singleton_iff.mp hz).symm ▸ hx)) (n:=∞)
  let b : One C2 ℝ := fun z => χ z • a z
  have sm : ContDiff ℝ ∞ b := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hu hy).1
    apply (contDiffAt_const (c:=(0 : C2 →L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [b,hz]
  have g : a =ᶠ[𝓝 x] b := by
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with z hz
    simp [b,hz]
  refine ⟨b,sm,EventuallyEq.trans ?_ (dOne_germ g)⟩
  filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
  have hB : LocallyExact B y := ⟨a,hy⟩
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,bundled_apply hB,hy.self_of_nhds.2]

def mixedFlux (a : One C2 ℝ) (B : PairField C2) (i j k : Fin 4) (x : C2) :=
  let w := bundled B x
  coeff a i x*w ![oriented j,oriented k] - coeff a j x*w ![oriented i,oriented k] +
    coeff a k x*w ![oriented i,oriented j]

theorem mixedFlux_germ {B : PairField C2} {x : C2} {b : One C2 ℝ}
    (hb : ContDiff ℝ ∞ b) (h : bundled B =ᶠ[𝓝 x] dOne b)
    (a : One C2 ℝ) (i j k : Fin 4) :
    mixedFlux a B i j k =ᶠ[𝓝 x] wedgeThree a b i j k := by
  filter_upwards [h] with y hy
  simp only [mixedFlux,hy,coeff_eval hb,wedgeThree]

theorem closed_divergence {B : PairField C2} (h : ∀ x, LocallyExact B x) {a : One C2 ℝ}
    (ha : ContDiff ℝ ∞ a) (x : C2) :
    formPfCross (dOne a x) (bundled B x) =
      derivAxis 0 (mixedFlux a B 1 2 3) x - derivAxis 1 (mixedFlux a B 0 2 3) x +
      derivAxis 2 (mixedFlux a B 0 1 3) x - derivAxis 3 (mixedFlux a B 0 1 2) x := by
  obtain ⟨b,hb,e⟩ := smooth_local_primitive (h x)
  have g (l i j k : Fin 4) : derivAxis l (mixedFlux a B i j k) x =
      derivAxis l (wedgeThree a b i j k) x :=
    congrArg (fun T : C2 →L[ℝ] ℝ => T (oriented l)) (mixedFlux_germ hb e a i j k).fderiv_eq
  rw [e.eq_of_nhds,g,g,g,g]
  exact mixed_wedge_divergence ha hb x


theorem integral_closed_mixed (μ : Measure C2) [μ.IsAddHaarMeasure]
    {a : One C2 ℝ} {B : PairField C2} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (h : ∀ x, LocallyExact B x) :
    Integrable (fun x => formPfCross (dOne a x) (bundled B x)) μ ∧
    (∫ x, formPfCross (dOne a x) (bundled B x) ∂μ)=0 := by
  have smoothFlux (i j k : Fin 4) : ContDiff ℝ ∞ (mixedFlux a B i j k) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨b,hb,e⟩ := smooth_local_primitive (h x)
    exact (three_smooth ha hb i j k).contDiffAt.congr_of_eventuallyEq (mixedFlux_germ hb e a i j k)
  have support (i j k : Fin 4) : HasCompactSupport (mixedFlux a B i j k) :=
    ca.mono fun x hx hzero => hx (by simp [mixedFlux,coeff,hzero])
  have inte (l i j k : Fin 4) : Integrable (derivAxis l (mixedFlux a B i j k)) μ :=
    (deriv_smooth (smoothFlux i j k) l).continuous.integrable_of_hasCompactSupport
      ((support i j k).fderiv_apply ℝ _)
  have vanish (l i j k : Fin 4) : (∫ x, derivAxis l (mixedFlux a B i j k) x ∂μ)=0 := by
    let g := mixedFlux a B i j k
    have sm := smoothFlux i j k
    have iv : Integrable (fun x => fderiv ℝ g x (oriented l)) μ := inte l i j k
    have eqn := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (f:=fun _ => (1:ℝ)) (g:=g)
      (v:=oriented l) (by simp) (by simpa only [one_mul] using iv)
      (by simpa [g] using sm.continuous.integrable_of_hasCompactSupport (support i j k))
      (fun x _ => differentiableAt_const _) (fun x _ => sm.differentiable (by simp) x)
    simpa [derivAxis,g] using eqn
  simp_rw [closed_divergence h ha]
  have ab : Integrable (fun x => derivAxis 0 (mixedFlux a B 1 2 3) x-derivAxis 1 (mixedFlux a B 0 2 3) x) μ :=
    (inte 0 1 2 3).sub (inte 1 0 2 3)
  have abc : Integrable (fun x => derivAxis 0 (mixedFlux a B 1 2 3) x-derivAxis 1 (mixedFlux a B 0 2 3) x+
      derivAxis 2 (mixedFlux a B 0 1 3) x) μ := ab.add (inte 2 0 1 3)
  refine ⟨abc.sub (inte 3 0 1 2),?_⟩
  rw [integral_sub abc (inte 3 0 1 2),integral_add ab (inte 2 0 1 3),
    integral_sub (inte 0 1 2 3) (inte 1 0 2 3)]
  simp only [vanish]; ring


theorem field_stokes (M : IndependentMarking) (e : ℍ) (i : ChartIndex)
    (μ : Measure C2) [μ.IsAddHaarMeasure] {a : One C2 ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) :
    Integrable (fun x => formPfCross (dOne a x) (bundled (M.field e i) x)) μ ∧
    (∫ x, formPfCross (dOne a x) (bundled (M.field e i) x) ∂μ) = 0 :=
  integral_closed_mixed μ ha ca ((M.tip (index i)).field_exact e i)

theorem exact_stokes (μ : Measure C2) [μ.IsAddHaarMeasure] {a b : One C2 ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) :
    Integrable (fun x => formPfCross (dOne a x) (dOne b x)) μ ∧
    (∫ x, formPfCross (dOne a x) (dOne b x) ∂μ) = 0 := by
  have eq : bundled (fun y u v => dOne b y ![u,v]) = dOne b := by
    funext x
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,bundled_apply (locallyExact_dOne hb x)]
  simpa only [eq] using integral_closed_mixed μ ha ca (locallyExact_dOne hb)

theorem wedge_variation (A B U V : Two) :
    formPfCross (A+U) (B+V) - formPfCross A B =
    formPfCross U B + formPfCross V A + formPfCross U V := by
  simp [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
  ring

theorem variation_stokes (M : IndependentMarking) (e f : ℍ) (i : ChartIndex)
    (μ : Measure C2) [μ.IsAddHaarMeasure] {a b : One C2 ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b) :
    let A := bundled (M.field e i)
    let B := bundled (M.field f i)
    let W := fun x => formPfCross (A x+dOne a x) (B x+dOne b x) - formPfCross (A x) (B x)
    Integrable W μ ∧ (∫ x, W x ∂μ) = 0 := by
  obtain ⟨i₁,h₁⟩ := M.field_stokes f i μ ha ca
  obtain ⟨i₂,h₂⟩ := M.field_stokes e i μ hb cb
  obtain ⟨i₃,h₃⟩ := exact_stokes μ ha ca hb
  intro A B W
  have eW : W = fun x => formPfCross (dOne a x) (B x) + formPfCross (dOne b x) (A x) + formPfCross (dOne a x) (dOne b x) := funext fun _ => wedge_variation _ _ _ _
  rw [eW]
  unfold A B
  refine ⟨(i₁.add i₂).add i₃,?_⟩
  have i₁₂ : Integrable (fun x => formPfCross (dOne a x) (bundled (M.field f i) x) + formPfCross (dOne b x) (bundled (M.field e i) x)) μ := i₁.add i₂
  rw [integral_add i₁₂ i₃,integral_add i₁ i₂,h₁,h₂,h₃,add_zero,add_zero]

end Ricci5.Kummer.Forms.IndependentMarking
