import Ricci5.KummerOrbitPointwiseFamily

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def boltValueAt (u : ℕ → SmoothPotentialTriple) (b : Tip) (s : Bool) (j : Fin 3) (z : ℂ) :=
  orbitLimit u ((ChartIndex.cap b s).atParam (boltParameter z)) j ![boltInc 1,boltInc Complex.I]

theorem bolt_curl_exact (a : SmoothPotentialTriple) (b : Tip) (s : Bool) (j : Fin 3) (z : ℂ) :
    planeCurl (boltOne (a.val j) b s) z =
      frameExact a ((ChartIndex.cap b s).atParam (boltParameter z)) j ![boltInc 1,boltInc Complex.I] := by
  let F := (ChartIndex.cap b s).atParam (boltParameter z)
  unfold planeCurl boltOne
  rw [dOne_pull boltInc.contDiff.contDiffAt (show ContDiffAt ℝ ∞ (covChart (a.val j) (.cap b s))
    (boltInc z) from a.property j F),boltInc.fderiv]
  rfl

theorem bolt_curl_transition (a : SmoothPotentialTriple) (b : Tip) (s : Bool)
    (j : Fin 3) {z : ℂ} (hz : z ≠ 0) :
    planeCurl (boltOne (a.val j) b s) z =
      |(fderiv ℝ invPlane z).det| • planeCurl (boltOne (a.val j) b (!s)) (invPlane z) := by
  have e : boltOne (a.val j) b s =ᶠ[𝓝 z] pullOne invPlane (boltOne (a.val j) b (!s)) :=
    (eventually_ne_nhds hz).mono fun _ hn => boltOne_overlap _ _ _ hn
  have germ : asOne (boltOne (a.val j) b s) =ᶠ[𝓝 z] asOne (pullOne invPlane (boltOne (a.val j) b (!s))) :=
    e.mono fun y hy => by simp only [asOne,hy]
  rw [←plane_inv_area (boltOne_smooth (a.property j) b (!s)) hz,planeCurl,planeCurl,dOne,dOne,
    Filter.EventuallyEq.extDeriv_eq germ]

theorem bolt_curl_bound {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {a K : ℝ} (ap : 0 < a)
    (b : Tip) (side : Bool) (j : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : SmoothPotentialTriple, M.WeightedEnergyBall a K v →
      ∀ z ∈ closedBall (0:ℂ) 1, ‖planeCurl (boltOne (v.val j) b side) z‖ ≤ B := by
  let i := ChartIndex.cap b side
  let : Nonempty i.domain := ⟨boltParameter 0⟩
  let P := M.scaledRows i 0 1 1
  let S := (rowJet P ∘ boltInc) '' closedBall (0:ℂ) 1
  have smooth : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.mpr (M.scaledRows_smooth _ _ _ _)
  have cp : IsCompact S := (isCompact_closedBall _ _).image
    ((smooth.continuous.prodMk (smooth.fderiv_right (m:=∞) (by simp)).continuous).comp boltInc.continuous)
  have kn : ∀ z ∈ S, negativeKernel z.1 := by
    rintro _ ⟨z,_,rfl⟩
    exact M.scaledRows_kernel i 0 zero_lt_one zero_lt_one _
  obtain ⟨G,gp,bd⟩ := scaled_control cp kn
  let L := frameRead j (boltInc 1) (boltInc Complex.I)
  refine ⟨‖L‖ * Real.sqrt (G*(K*gain a)^2),by positivity,?_⟩
  intro v stay z hz
  have eq : zoom 0 1 1 (boltInc z) = boltInc z := by
    change (0:C2) + (1:ℝ) • boltInc z = _
    simp
  have dom : boltInc z ∈ M.zoomDomain i 0 1 1 := by
    change zoom 0 1 1 (boltInc z) ∈ M.activeChart i
    rw [eq]
    refine ⟨?_,mem_univ _⟩
    rw [i.chart_target]
    exact (boltParameter z).property
  have ub := bd M h det i 0 zero_lt_one zero_lt_one _ dom
    (show rowJet P (boltInc z) ∈ S from ⟨z,hz,rfl⟩) v
  have sq := ub.trans (mul_le_mul_of_nonneg_left (stay.uniform h ap _) gp.le)
  have read : planeCurl (boltOne (v.val j) b side) z = L (chartTriple i 0 1 1 v (boltInc z)) := by
    rw [bolt_curl_exact]
    change _ = liftTwo 1 1 (exactTest (v.val j) i (zoom 0 1 1 (boltInc z))) ![_,_]
    rw [eq,liftTwo_same zero_lt_one]
    rfl
  rw [read]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le sq) (norm_nonneg _))

theorem invPlane_integrable {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun z => |(fderiv ℝ invPlane z).det| • f (invPlane z)) := by
  let s : Set ℂ := {0}ᶜ
  have ms : MeasurableSet s := (measurableSet_singleton _).compl
  have ae : ∀ᵐ z : ℂ, z ∈ s := by simp [s,ae_iff]
  have inj : InjOn invPlane s := inv_injective.injOn
  have dif : ∀ z ∈ s, HasFDerivWithinAt invPlane (fderiv ℝ invPlane z) s z :=
    fun z hz => ((plane_inv_smooth hz).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms dif inj f).mp
    hf.integrableOn
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ae] at h

theorem bolt_dominator {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {a K : ℝ} (ap : 0 < a)
    (b : Tip) (side : Bool) (j : Fin 3) :
    ∃ f : ℂ → ℝ, Integrable f ∧ ∀ v : SmoothPotentialTriple, M.WeightedEnergyBall a K v →
      ∀ z, ‖planeCurl (boltOne (v.val j) b side) z‖ ≤ f z := by
  obtain ⟨B,bp,bd⟩ := bolt_curl_bound (K:=K) h det ap b side j
  obtain ⟨D,dp,dd⟩ := bolt_curl_bound (K:=K) h det ap b (!side) j
  let S := closedBall (0:ℂ) 1
  let f := S.indicator (fun _ => B)
  let g := S.indicator (fun _ => D)
  have ic (c : ℝ) : Integrable (S.indicator (fun _ => c)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨_,(ic B).add (invPlane_integrable (ic D)),?_⟩
  intro v hv z
  change _ ≤ f z + |(fderiv ℝ invPlane z).det| • g (invPlane z)
  rw [smul_eq_mul]
  by_cases hz : z ∈ S
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (abs_nonneg _)
      (indicator_nonneg (fun _ _ => dp) _))
    unfold f
    rw [indicator_of_mem hz]
    exact bd v hv z hz
  have large : 1 < ‖z‖ := lt_of_not_ge fun t => hz (mem_closedBall_zero_iff.mpr t)
  have nz := norm_pos_iff.mp (zero_lt_one.trans large)
  have mem : invPlane z ∈ S := mem_closedBall_zero_iff.mpr (by
    rw [invPlane,norm_inv];exact inv_le_one_of_one_le₀ large.le)
  refine le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ => bp) _) ?_
  unfold g
  rw [bolt_curl_transition v b side j nz,norm_smul,Real.norm_eq_abs,abs_abs,indicator_of_mem mem]
  exact mul_le_mul_of_nonneg_left (dd v hv _ mem) (abs_nonneg _)

theorem bolt_curl_limit {u : ℕ → SmoothPotentialTriple}
    (cv : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F)
    (b : Tip) (s : Bool) (j : Fin 3) (z : ℂ) :
    Tendsto (fun n => planeCurl (boltOne ((u n).val j) b s) z) atTop
      (𝓝 (boltValueAt u b s j z)) := by
  simp only [bolt_curl_exact]
  exact ((frameRead j (boltInc 1) (boltInc Complex.I)).continuous.tendsto _).comp
    (cv ((ChartIndex.cap b s).atParam (boltParameter z))).limit

theorem bolt_limit_stokes {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {a K : ℝ} (ap : 0 < a)
    {u : ℕ → SmoothPotentialTriple} (stay : ∀ n, M.WeightedEnergyBall a K (u n))
    (cv : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F)
    (b : Tip) (side : Bool) (j : Fin 3) :
    Integrable (boltValueAt u b side j) ∧ (∫ z, boltValueAt u b side j z) = 0 := by
  obtain ⟨f,hf,bd⟩ := bolt_dominator (K:=K) h det ap b side j
  let g := fun n => planeCurl (boltOne ((u n).val j) b side)
  have st (n) : Integrable (g n) ∧ (∫ z, g n z) = 0 :=
    bolt_stokes ((u n).property j) b side
  have hm := fun n => (st n).1.aestronglyMeasurable
  have dom (n) : ∀ᵐ z, ‖g n z‖ ≤ f z := Eventually.of_forall (bd _ (stay n))
  have lim : ∀ᵐ z, Tendsto (fun n => g n z) atTop (𝓝 (boltValueAt u b side j z)) :=
    Eventually.of_forall (bolt_curl_limit cv b side j)
  constructor
  · apply hf.mono' (aestronglyMeasurable_of_tendsto_ae _ hm lim)
    exact Eventually.of_forall fun z => le_of_tendsto (bolt_curl_limit cv b side j z).norm
      (Eventually.of_forall fun n => bd _ (stay n) z)
  have conv := tendsto_integral_of_dominated_convergence f hm hf dom lim
  simp_rw [fun n => (st n).2] at conv
  exact tendsto_nhds_unique conv tendsto_const_nhds

def limitTriple (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    {y : Resolved} (F : SurfaceFrame y) (j : Fin 3) : Two :=
  M.markedTest (axis (A j)) F.index F.parameter.val + orbitLimit u F j

def limitDensity (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (j : Fin 3) (b : Tip) (s : Bool) (z : ℂ) : ℝ :=
  M.limitTriple A u ((ChartIndex.cap b s).atParam (boltParameter z)) j
    ![boltInc 1,boltInc Complex.I]

theorem limit_period {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {a K : ℝ} (ap : 0 < a)
    {u : ℕ → SmoothPotentialTriple} (stay : ∀ n, M.WeightedEnergyBall a K (u n))
    (cv : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F)
    (A : Mat) (b : Tip) (side : Bool) (j : Fin 3) :
    Integrable (M.limitDensity A u j b side) ∧
    (∫ z, M.limitDensity A u j b side z) = ∫ z, M.axisDensity (A j) b side z := by
  have e : M.limitDensity A u j b side = fun z =>
      M.axisDensity (A j) b side z + boltValueAt u b side j z := by
    funext z
    let F : SurfaceFrame (exceptionalLine b side z) := ⟨.cap b side,boltParameter z,rfl⟩
    have act : exceptionalLine b side z ∈ F.index.active M.atlas.S := mem_univ _
    have hv (v : ℂ) : F.components (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) z v) =
        boltInc v := exceptionalLine_components b side z v
    unfold limitDensity limitTriple axisDensity boltValueAt
    rw [ContinuousAlternatingMap.add_apply,M.form_in_frame (e:=axis (A j)) rfl F act,hv,hv]
    exact congrArg (· + orbitLimit u F j ![boltInc 1,boltInc Complex.I])
      (bundled_apply ((M.tip (index F.index)).field_exact _ F.index F.parameter.val) _ _)
  obtain ⟨ib,eb⟩ := bolt_limit_stokes h det ap stay cv b side j
  have ia := M.axisDensity_integrable (A j) b side
  rw [e]
  exact ⟨ia.add ib,by rw [integral_add ia ib,eb,add_zero]⟩

end Ricci5.Kummer.Forms.IndependentMarking
