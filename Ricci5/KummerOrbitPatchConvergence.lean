import Ricci5.KummerOrbitInteriorJets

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

theorem zoom_ae {P : Resolved → Prop} (hp : ∀ᵐ y ∂flatMeasure, P y)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∀ᵐ x ∂windowHaar, zoom o r t x ∈ i.chart.target → P (i.chart.symm (zoom o r t x)) := by
  have h := ae_restrict_of_ae (s:=i.chart.source) hp
  rw [flat_chart_restrict,Measure.ae_ennreal_smul_measure_iff (chart_weight_pos i)] at h
  have a := ae_of_ae_map (i.chart.continuousOn_symm.aemeasurable
    i.chart.open_target.measurableSet) h
  rw [ae_restrict_iff' i.chart.open_target.measurableSet] at a
  apply ae_of_ae_map (f:=zoom o r t) (p:=fun z => z ∈ i.chart.target → P (i.chart.symm z))
    (zoom_smooth o r t).continuous.measurable.aemeasurable
  rw [zoom_measure o hr ht]
  exact Measure.ae_smul_measure a _

def FrameConverges (u : ℕ → SmoothPotentialTriple) {y : Resolved} (F : SurfaceFrame y) :=
  ∃ X : ChartTriple, Tendsto (fun n => frameExact (u n) F) atTop (𝓝 X)

theorem FrameConverges.change {u : ℕ → SmoothPotentialTriple} {y : Resolved}
    {F : SurfaceFrame y} (h : FrameConverges u F) (G : SurfaceFrame y) :
    FrameConverges u G := by
  let T := fderiv ℝ (F.chart ∘ G.chart.symm) G.parameter.val
  let L : Two →L[ℝ] Two := ContinuousAlternatingMap.compContinuousLinearMapCLM T
  obtain ⟨X,hx⟩ := h
  refine ⟨fun j => L (X j),tendsto_pi_nhds.mpr ?_⟩
  intro j
  have e (n : ℕ) : frameExact (u n) G j = L (frameExact (u n) F j) := by
    ext z
    have hz : z = ![z 0,z 1] := by funext k; fin_cases k <;> rfl
    rw [hz]
    change _ = frameExact (u n) F j (T ∘ ![z 0,z 1])
    rw [show T ∘ ![z 0,z 1] = ![T (z 0),T (z 1)] by funext k; fin_cases k <;> rfl]
    exact covDerivative_change ((u n).property j) G F _ _
  simp only [e]
  exact (L.continuous.tendsto _).comp (tendsto_pi_nhds.mp hx j)

theorem chartTriple_ae {M : IndependentMarking} {u : ℕ → SmoothPotentialTriple}
    (cv : ∀ᵐ y ∂flatMeasure, FrameConverges u (M.atlas.frame y))
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∀ᵐ x ∂windowHaar, zoom o r t x ∈ i.chart.target →
      CauchySeq (fun n => chartTriple i o r t (u (n+1)) x) := by
  filter_upwards [zoom_ae cv i o hr ht] with x hx
  intro tx
  let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ tx⟩
  have c := hx tx
  rw [show i.chart.symm (zoom o r t x) = i.param p from i.chart_symm_param p] at c
  obtain ⟨X,h⟩ := c.change (i.atParam p)
  have lim : Tendsto (fun n => chartTriple i o r t (u n) x) atTop (𝓝 fun j => liftTwo r t (X j)) :=
    tendsto_pi_nhds.mpr fun j =>
      ((liftTwo r t).continuous.tendsto _).comp (tendsto_pi_nhds.mp h j)
  exact (lim.comp (tendsto_add_atTop_nat 1)).cauchySeq

theorem cauchy_interior {E : Type} [MetricSpace E] {f : ℕ → C2 → E} {L : ℝ}
    (lp : 0 ≤ L) (lip : ∀ n, ∀ x ∈ ball (0:C2) (1/2), ∀ y ∈ ball (0:C2) (1/2),
      dist (f n x) (f n y) ≤ L * dist x y)
    (ae : ∀ᵐ z ∂windowHaar, z ∈ ball (0:C2) (1/2) → CauchySeq (fun n => f n z))
    (x : C2) (hx : x ∈ ball (0:C2) (1/2)) : CauchySeq (fun n => f n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  let d := ε/3/(L+1)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨z,hz,good⟩ := (Measure.dense_of_ae ae).inter_open_nonempty _
    (isOpen_ball.inter isOpen_ball) (show (ball x d ∩ ball (0:C2) (1/2)).Nonempty from
      ⟨x,mem_ball_self dp,hx⟩)
  have lz : L * dist z x < ε/3 := by
    have a := (lt_div_iff₀ (by positivity : 0 < L+1)).mp (mem_ball.mp hz.1)
    linarith only [a,dist_nonneg (x:=z) (y:=x)]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (good hz.2) (ε/3) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  have a := (lip n z hz.2 x hx).trans_lt lz
  rw [dist_comm] at a
  exact (dist_triangle4 _ (f n z) (f m z) _).trans_lt (by
    linarith only [a,hN n hn m hm,(lip m z hz.2 x hx).trans_lt lz])

theorem patch_cauchy {M : IndependentMarking} {u : ℕ → SmoothPotentialTriple}
    (cv : ∀ᵐ y ∂flatMeasure, FrameConverges u (M.atlas.frame y))
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t D : ℝ} (hr : 0 < r) (ht : 0 < t)
    (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t)
    (reg : ∀ n, SmoothWindow (chartTriple i o r t (u (n+1))) D)
    (x : C2) (hx : x ∈ ball (0:C2) (1/2)) :
    CauchySeq (fun n => chartTriple i o r t (u (n+1)) x) := by
  obtain ⟨L,lp,lip⟩ := patch_lipschitz M i o r t D dom
  refine cauchy_interior (f:=fun n => chartTriple i o r t (u (n+1))) lp
    (fun n z hz y hy => lip _ (reg n) [] (by simp [Short]) (by simp) z
      (ball_subset_closedBall hz) y (ball_subset_closedBall hy)) ?_ x hx
  filter_upwards [chartTriple_ae cv i o hr ht] with z hz
  intro h
  exact hz (dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)
    (ball_subset_closedBall h))).1

def orbitLimit (u : ℕ → SmoothPotentialTriple) {y : Resolved} (F : SurfaceFrame y) : ChartTriple :=
  limUnder atTop (fun n => frameExact (u n) F)

theorem FrameConverges.limit {u : ℕ → SmoothPotentialTriple} {y : Resolved}
    {F : SurfaceFrame y} (h : FrameConverges u F) :
    Tendsto (fun n => frameExact (u n) F) atTop (𝓝 (orbitLimit u F)) :=
  tendsto_nhds_limUnder h

theorem OrbitPatches.all_frames {M : IndependentMarking} {u : ℕ → SmoothPotentialTriple}
    (patches : M.OrbitPatches u) (cv : ∀ᵐ y ∂flatMeasure, FrameConverges u (M.atlas.frame y))
    {y : Resolved} (F : SurfaceFrame y) : FrameConverges u F := by
  obtain ⟨i,inst,o,r,t,D,eq,hr,ht,dom,reg⟩ := patches y
  have c := patch_cauchy cv i o hr ht dom reg 0 (mem_ball_self (by norm_num))
  obtain ⟨B,lim⟩ := cauchySeq_tendsto_of_complete c
  have tx : o ∈ i.chart.target := by
    simpa [zoom] using (dom (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 2))).1
  let p : i.domain := ⟨o,i.chart_target ▸ tx⟩
  have same : i.param p = y := (i.chart_symm_param p).symm.trans eq
  have conv : FrameConverges u (i.atParam p) := by
    refine ⟨fun j => liftTwo r⁻¹ t⁻¹ (B j),tendsto_pi_nhds.mpr ?_⟩
    intro j
    apply (tendsto_add_atTop_iff_nat 1).mp
    have a := ((liftTwo r⁻¹ t⁻¹).continuous.tendsto _).comp (tendsto_pi_nhds.mp lim j)
    apply a.congr
    intro n
    simp only [Function.comp_apply,chartTriple,scaledExact,liftTwo_inverse hr ht,zoom,map_zero,add_zero]
    rfl
  subst same
  exact conv.change F

theorem orbitLimit_change {u : ℕ → SmoothPotentialTriple} {y : Resolved}
    (F G : SurfaceFrame y) (cv : FrameConverges u F) (j : Fin 3) :
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    orbitLimit u F j = (orbitLimit u G j).compContinuousLinearMap T := by
  intro T
  let L : Two →L[ℝ] Two := ContinuousAlternatingMap.compContinuousLinearMapCLM T
  have li := (L.continuous.tendsto _).comp (tendsto_pi_nhds.mp (cv.change G).limit j)
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp cv.limit j)
  apply li.congr
  intro n
  ext z
  have hz : z = ![z 0,z 1] := by funext k; fin_cases k <;> rfl
  rw [hz]
  change frameExact (u n) G j (T ∘ ![z 0,z 1]) = _
  rw [show T ∘ ![z 0,z 1] = ![T (z 0),T (z 1)] by funext k; fin_cases k <;> rfl]
  exact (covDerivative_change ((u n).property j) F G _ _).symm

end Ricci5.Kummer.Forms.IndependentMarking
