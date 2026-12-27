import Ricci5.KummerOrbitB1Slice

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
local instance instB1UniformTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}
    {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

/-- Every estimate below is uniform in the period directions and the small
scale. The families are indexed by actual charts, including their center
and unchanging coordinate map. -/
structure B1Uniform (a : ModeConstants c C) (ε : ℝ) : Prop where
  model : GluingEstimate a ε
  triple : ∀ n k, MixedInteriorBounds (fun _ : GluingChart a ε => a.ball)
    GluingChart.wt GluingChart.tripleError n k (1/4)
  metric : ∀ n k, MixedInteriorBounds (fun _ : GluingChart a ε => a.ball)
    GluingChart.wt GluingChart.metricError n k (1/4)
  omega : ∀ n k, MixedInteriorBounds (fun _ : ModePoint a ε => a.ball) ModePoint.decay
    (ModeChart.omega ∘ ModePoint.read) n k (1/4)
  tensor : ∀ n k, MixedInteriorBounds (fun _ : ModePoint a ε => a.ball) ModePoint.decay
    (ModeChart.tensor ∘ ModePoint.read) n k (1/4)
  innerForm : ∀ n k, MixedInteriorBounds (fun _ : EHChart a ε => a.ball)
    EHChart.amount EHChart.formGap n k (1/4)
  innerTensor : ∀ n k, MixedInteriorBounds (fun _ : EHChart a ε => a.ball)
    EHChart.amount EHChart.tensorGap n k (1/4)
  cover : ∀ N : ℝ, 0 < N → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R},
      ∀ h : GluingFamily a ε p s, R^8 < ρ → h.HasModelCover N

theorem GluingEstimate.uniform (h : GluingEstimate a ε) (hc : 0 < c) : B1Uniform a ε :=
  ⟨h,fun n k => (h.mixed n k le_rfl).1,fun n k => (h.mixed n k le_rfl).2,
    fun n k => (mode_decay_mixed a ε n k).1,fun n k => (mode_decay_mixed a ε n k).2,
    fun n k => (h.core_mixed hc n k le_rfl).1,fun n k => (h.core_mixed hc n k le_rfl).2,
    fun _ => model_cover_radius a ε hc⟩

/-- All tensors and metrics in a slice are read on the given Kummer resolution.
The harmonic atlas includes the projection, trace, divergence, and kernel equations. -/
structure B1Slice (t : ModeSlice P R) (ξ : Labels) : Prop where
  parallel : t.M.ParallelAtlas t.A t.seq
  metric : t.M.OrientedMetric t.A t.seq
  ricci : t.M.RicciFlatAtlas t.A t.seq
  volume : t.M.HasMetricVolume t.A t.seq kummerVolume
  model : ∀ j, t.M.ClosedProbe (t.M.markedTest (component j))
  periods : ∀ b side j, Integrable (t.M.fundamentalDensity t.A t.seq j b side) ∧
    (∫ z : ℂ, t.M.fundamentalDensity t.A t.seq j b side z) = ξ b j
  harmonic : t.M.GlobalModeData t.A t.seq (RealGeometry.smoothMetric P) t.X t.F t.Q
  dual : ∀ b, t.M.ExceptionalDual b (t.F b)
  modes : t.M.PeriodModes t.A t.seq t.F t.Q ξ
  basis : ∃ E, t.orthonormal E

theorem GluingFamily.slice (h : GluingFamily a ε p s) {u} (hu : u ∈ a.ball) :
    B1Slice (s u) (relativePeriod (R^8) p u) := by
  obtain ⟨per,par,ori,ric,mode,dual,_⟩ := h.period u hu
  exact ⟨par,ori,ric,(s u).sol.metricVolume,(s u).closed_model,per,(s u).data,dual,mode,
    (s u).exists_orthonormal⟩

/-- This is a single parameter family for all orders of all the estimates. -/
structure B1Family (a : ModeConstants c C) (ε : ℝ) (K L D : ℕ → ℝ)
    (p : Labels) (s : Labels → ModeSlice P R) : Prop extends GluingFamily a ε p s where
  geometry : ∀ u ∈ a.ball, B1Slice (s u) (relativePeriod (R^8) p u)
  charts : ∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
    z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width a.θ ∧ z.site.active z.M.collarAtlas ∧
    z.site.coord y = 0 ∧ z.site.jointTriple s a.ball ∧ ModeJoint s a.ball z.site ∧
    ∀ u ∈ a.ball, ∀ x ∈ ball (0:C2) (1/4),
      ContDiffAt ℝ ∞ (metricEntries ∘ uncurry (z.site.familyFrame s)) (u,x)
  marking : ∃ σ : Tip → Bool, ∀ u ∈ a.ball,
    (s u).M.Realizes (relativePeriod (R^8) p (preimageShift (R^8) p u)) σ
  rawPeriodError : ∀ side, ∀ u ∈ a.ball, ∀ n,
    ‖iteratedFDeriv ℝ n (fun v => (s v).rawPeriods side - (s v).exactPeriods side) u‖ ≤
      D n * (R^8)^6
  tail : ∀ u ∈ a.ball, ∀ n, TensorLabelTail s u n (K n)
  gram : ∀ u ∈ a.ball, ∀ E, (s u).orthonormal E →
    (s u).M.tensorGram (s u).A (s u).seq (s u).Q E = prescribedGram (R^8) p u
  gramJets : ∀ u ∈ a.ball, ∀ n i l,
    ‖iteratedFDeriv ℝ n (fun v => prescribedGram (R^8) p v i l -
      (if i = l then 1 else 0)) u‖ ≤ L n * (R^8)^4

theorem uniform_family (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ModeConstants c C, ∃ ε r : ℝ, ∃ K L D : ℕ → ℝ, 0 < ε ∧ 0 < r ∧
      (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧ B1Uniform a ε ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
        ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R), B1Family a ε K L D p s := by
  obtain ⟨a,ε,r,ep,rp,e,f⟩ := prescribed_gluing_family hc hC
  obtain ⟨ρ,D,ρp,dp,shift⟩ := raw_shift_rate a ε hC
  obtain ⟨L,lp,gram⟩ := gram_rate a ε hC
  choose K kp tail using a.labelTail
  refine ⟨a,ε,min r (min ρ 1),K,L,D,ep,by positivity,kp,lp,dp,e.uniform hc,?_⟩
  intro R hr p band
  obtain ⟨r₁,r₂,r₃⟩ : R < r ∧ R < ρ ∧ R < 1 := by simpa only [lt_min_iff] using hr.2
  obtain ⟨P,s,h⟩ := f R ⟨hr.1,r₁⟩ p band
  obtain ⟨σ,mark⟩ := h.raw_map
  have low := lt_of_le_of_lt (pow_le_of_le_one hr.1.le r₃.le (show 8 ≠ 0 by decide)) r₂
  refine ⟨P,s,h,fun _ hu => h.slice hu,?_,⟨σ,fun u hu => (mark u hu).1⟩,
    shift h low,fun _ hu n => tail n h.toControlledModes h.scale hu,
    fun _ hu => h.actual_gram hu,gram h⟩
  intro y
  obtain ⟨z,za,hm,zy,w,ac⟩ := h.cover y
  let i := h.chart z za hm w ac
  exact ⟨z,za,hm,zy,w,ac,zy ▸ z.center_site.2,i.ctrl.joint,i.ctrl.reg,
    fun _ hu _ hx => (i.joint hu hx).2.1⟩

end Ricci5.Kummer.Forms.IndependentMarking
