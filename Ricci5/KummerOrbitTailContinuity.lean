import Ricci5.KummerOrbitTailChange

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

set_option synthInstance.maxHeartbeats 500000
local instance instTailContinuityTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R c C : ℝ} {a : ModeConstants c C}
  {s : Labels → ModeSlice P R} {p u : Labels}

theorem ModeChart.tensorJet_regular (i : ModeChart a) (hu : u ∈ a.ball)
    (l : List Labels) {x : C2} (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (i.tensorJet l u) x := by
  have d := (relativeJet_smooth l (i.tensor_regular u hu x hx)).comp
    (f:=fun z : C2 => (u,z)) x (contDiffAt_const.prodMk contDiffAt_id)
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  have sm : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ (uncurry i.tensor) (t,z) :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hu) fun t ht => i.tensor_regular t ht z hz
  exact (relativeJet_slice l sm).self_of_nhds.symm

theorem ModeChart.tailSquare_continuous (i : ModeChart a) (hu : u ∈ a.ball)
    (l : List Labels) (j : Fin 3) {x : C2} (hx : x ∈ ball (0:C2) (1/4)) :
    ContinuousAt (fun z => tailSquare (i.frame u z) (i.tensorJet l u z) j) x := by
  have cf := (i.frame_control u hu x hx).1.continuousAt
  have ct := (i.tensorJet_regular hu l (modeDisk_sub (ball_subset_closedBall hx))).continuousAt
  have hw := unitRegion_unit (i.frame_mem hu hx)
  unfold tailSquare
  exact tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun k _ =>
    (((tailEval_continuous hw j q k).comp cf).clm_apply ct).pow 2

theorem modeContraction_inv (v : C2) : modeContraction ((8:ℝ) • v) = v := by
  change (0:C2) + (1/8:ℝ) • (8:ℝ) • v = v
  rw [zero_add,smul_smul]
  norm_num

theorem modeContraction_zero : modeContraction 0 = 0 := by
  simpa using modeContraction_inv 0

theorem ScaleChart.center_site {d D : ℝ} (z : ScaleChart d D) :
    z.y ∈ z.site.region ∧ z.site.coord z.y = 0 := by
  have h : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  rw [←z.site_zero]
  exact ⟨z.site.mem_region h,z.site.coord_point h⟩

abbrev TangentBases := ∀ y : Resolved, Module.Basis (Fin 4) ℝ (RTangent y)

def ModeSlice.orthonormal (t : ModeSlice P R) (E : TangentBases) :=
  ∀ y, t.M.MetricBasis t.A t.seq y (E y)

theorem ModeSlice.exists_orthonormal (t : ModeSlice P R) : ∃ E, t.orthonormal E := by
  choose E he using t.data.metricBasis
  exact ⟨E,he⟩

theorem ControlledModes.labelSquare_continuous (h : ControlledModes a p s)
    (hu : u ∈ a.ball) (b : Tip) (j : Fin 3) (l : List Labels) {E : TangentBases}
    (he : (s u).orthonormal E) : Continuous (fun y => labelSquare s b j l u y (E y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨z,za,hp,zy,w,act⟩ := h.cover y
  let i : ModeChart a := ⟨P,R,s,z,b,h.estimates z za hp w act⟩
  have cen := z.center_site
  rw [zy] at cen
  let x := fun t => (8:ℝ) • z.site.coord t
  have cx : ContinuousAt x y := (continuousAt_const (y:=(8:ℝ))).smul (z.site.coord_continuous cen.1)
  have hx : x y ∈ ball (0:C2) (1/4) := by
    simp only [x,cen.2,smul_zero]
    exact mem_ball_self (by norm_num)
  apply ((i.tailSquare_continuous hu l j hx).comp cx).congr_of_eventuallyEq
  filter_upwards [z.site.open_region.mem_nhds cen.1,cx (isOpen_ball.mem_nhds hx)] with t ht xt
  exact i.labelSquare_eq hu xt ht (modeContraction_inv _) l j (he t)

def weightedLabelSquare (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3) (l : List Labels)
    (u : Labels) (E : TangentBases) (y : Resolved) :=
  radiusAt (R^8) y ^ 2 * labelSquare s b j l u y (E y)

theorem ControlledModes.weightedLabel_integrable (h : ControlledModes a p s)
    (hu : u ∈ a.ball) (b : Tip) (j : Fin 3) (l : List Labels) {E : TangentBases}
    (he : (s u).orthonormal E) :
    Integrable (weightedLabelSquare s b j l u E) flatMeasure := by
  have c : Continuous (fun y => radiusAt (R^8) y ^ 2) :=
    ((fourth_continuous (R^8)).rpow_const (fun _ => Or.inr (by norm_num))).pow 2
  exact (c.mul (h.labelSquare_continuous hu b j l he)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)


/-- The density bound only uses a chart centered at the given point. -/
theorem ModeConstants.weightedLabel_bound (a : ModeConstants c C) (n : ℕ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels},
      ControlledModes a p s → R^8 ≤ 1 → u ∈ a.ball →
      ∀ (b : Tip) (j : Fin 3) (l : List Labels), ShortLabels l → l.length = n →
      ∀ E : TangentBases, (s u).orthonormal E → ∀ r : ℝ, ∀ y ∈ tipTail b r,
        weightedLabelSquare s b j l u E y ≤ B * (R^8)^4 * tailEnvelope L (R^8) r y := by
  obtain ⟨B,bp,bd⟩ := a.tailSquare_bound n
  obtain ⟨L,lp,bw⟩ := tailEnvelope_bound (relativeFloor c) (shiftFactor c C)
  refine ⟨B,L,bp,lp,?_⟩
  intro P R s p u h hr hu b j l sh len E he r y hy
  obtain ⟨z,za,hp,zy,w,act⟩ := h.cover y
  let i : ModeChart a := ⟨P,R,s,z,b,h.estimates z za hp w act⟩
  have cen := z.center_site
  rw [zy] at cen
  have hz : (0:C2) ∈ Metric.ball (0:C2) (1/4) := mem_ball_self (by norm_num)
  have e : labelSquare s b j l u y (E y) ≤ B * normalWeight z b ^ 2 :=
    (i.labelSquare_eq hu hz cen.1 (modeContraction_zero.trans cen.2.symm) l j (he y)).trans_le
      (bd i u hu 0 hz l sh len j)
  have wt := bw z (za.trans_le hr) b r (zy.symm ▸ hy)
  rw [za,zy] at wt
  unfold weightedLabelSquare
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans
  rw [mul_left_comm, mul_assoc B]
  exact mul_le_mul_of_nonneg_left wt bp

def labelTailMass (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3) (l : List Labels)
    (u : Labels) (E : TangentBases) (r : ℝ) :=
  ∫ y in tipTail b r, weightedLabelSquare s b j l u E y ∂kummerVolume

theorem ModeConstants.labelTail_mass (a : ModeConstants c C) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels},
      ControlledModes a p s → R^8 ∈ Ioc (0:ℝ) 1 → u ∈ a.ball →
      ∀ (b : Tip) (j : Fin 3) (l : List Labels), ShortLabels l → l.length = n →
      ∀ E : TangentBases, (s u).orthonormal E → ∀ r : ℝ, 0 < r →
        labelTailMass s b j l u E r ≤ K * (R^8)^4 * (1/r^2 + 1) := by
  obtain ⟨B,L,bp,lp,bd⟩ := a.weightedLabel_bound n
  obtain ⟨U,up,est⟩ := tailEnvelope_integral lp
  refine ⟨B*U/2,by positivity,?_⟩
  intro P R s p u h hr hu b j l sh len E he r rp
  have i := (h.weightedLabel_integrable hu b j l he).indicator (tipTail_meas b r)
  obtain ⟨it,bt⟩ := est _ hr r rp
  have nn : 0 ≤ B * (R^8)^4 := by positivity
  have le : (tipTail b r).indicator (weightedLabelSquare s b j l u E) ≤ᵐ[flatMeasure]
      fun y => B * (R^8)^4 * tailEnvelope L (R^8) r y := by
    filter_upwards with y
    by_cases hy : y ∈ tipTail b r
    · rw [indicator_of_mem hy]
      exact bd h hr.2 hu b j l sh len E he r y hy
    rw [indicator_of_notMem hy]
    exact mul_nonneg nn (tailEnvelope_nonneg lp _ _ _)
  rw [labelTailMass,←integral_indicator (tipTail_meas b r),kummerVolume_integral]
  apply (div_le_div_of_nonneg_right (integral_mono_ae i (it.const_mul (B*(R^8)^4)) le)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [integral_const_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bt nn)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)


/-- All unit relative directions are allowed.  The volume is the metric volume,
and the frame used to evaluate the norm need not be a smooth choice. -/
def TensorLabelTail (s : Labels → ModeSlice P R) (u : Labels) (n : ℕ) (K : ℝ) : Prop :=
  ∀ (b : Tip) (j : Fin 3) (l : List Labels), ShortLabels l → l.length = n →
    ∀ E : TangentBases, (s u).orthonormal E → ∀ N : ℝ, 0 < N →
      Real.sqrt (labelTailMass s b j l u E (N * R^8)) ≤ K * (R^8/N + (R^8)^2)

theorem ModeConstants.labelTail (a : ModeConstants c C) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels},
      ControlledModes a p s → R^8 ∈ Ioc (0:ℝ) 1 → u ∈ a.ball → TensorLabelTail s u n K := by
  obtain ⟨D,dp,f⟩ := a.labelTail_mass n
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro P R s p u h hr hu b j l sh len E he N hp
  have ap := hr.1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (f h hr hu b j l sh len E he (N*R^8) (mul_pos hp ap)).trans ?_⟩
  rw [mul_pow (Real.sqrt D),Real.sq_sqrt dp,mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ dp
  generalize R^8 = t at ap ⊢
  calc
    _ = (t/N)^2 + (t^2)^2 := by field_simp
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ t/N by positivity) (sq_nonneg t)]

theorem prescribed_tensor_tail_all (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ModeConstants c C, ∃ ε : ℝ, ∃ K : ℕ → ℝ, 0 < ε ∧ (∀ n, 0 ≤ K n) ∧
    ∀ R ∈ Ioo (0:ℝ) ε, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R), ControlledModes a p s ∧
    ∀ u ∈ a.ball, (∃ E, (s u).orthonormal E) ∧
      (s u).M.HasMetricVolume (s u).A (s u).seq kummerVolume ∧
      ∀ n, TensorLabelTail s u n (K n) := by
  obtain ⟨a,ε,ep,g⟩ := controlled_mode_family hc hC
  choose K kp tail using a.labelTail
  refine ⟨a,min ε 1,K,lt_min ep one_pos,kp,?_⟩
  intro R hr p band
  obtain ⟨re,r1⟩ := lt_min_iff.mp hr.2
  obtain ⟨P,s,h⟩ := g R ⟨hr.1,re⟩ p band
  exact ⟨P,s,h,fun u hu => ⟨(s u).exists_orthonormal,(s u).sol.metricVolume,
    fun n => tail n h ⟨pow_pos hr.1 _,pow_le_one₀ hr.1.le r1.le⟩ hu⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
