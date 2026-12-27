import Ricci5.KummerOrbitGluingFrame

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
local instance instGluingMetricTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}

/-- Small-scale comparison in the same chart for all parameters, with the
unnormalized, closed model triple. -/
structure GluingEstimate (a : ModeConstants c C) (ε : ℝ) : Prop where
  triple : FamilyJets a.ball GluingChart.wt (fun i : GluingChart a ε => i.raw - i.frame)
  definite : ∀ i : GluingChart a ε, ∀ u ∈ a.ball, ∀ x ∈ ball (0:C2) (1/4),
    DefiniteFrame (i.raw u x)
  metric : FamilyJets a.ball GluingChart.wt (fun i : GluingChart a ε =>
    fun u => metricEntries ∘ i.raw u - metricEntries ∘ i.frame u)

theorem gluing_estimate (a : ModeConstants c C) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ GluingEstimate a ε := by
  let _ := two_finite
  obtain ⟨η,ep,hd⟩ := GluingChart.raw_difference a hC
  have cp := unitRegion_compact (a.H 0 0)
  obtain ⟨ρ,rp,near⟩ := cp.exists_cthickening_subset_open definite_open
    (fun _ h => (unitRegion_unit h).definite)
  obtain ⟨B,b⟩ := hd
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ | |B 0 0| * t^2 < ρ} ∈ 𝓝 0 from
      (continuous_const.mul (continuous_id.pow 2)).continuousAt.eventually_lt continuousAt_const
        (by simpa using rp))
  let ε := min η r
  let I := GluingChart a ε
  have d : FamilyJets a.ball GluingChart.wt (fun i : I => i.raw - i.frame) :=
    ⟨B,fun i => b (i.extend (min_le_left _ _))⟩
  have mem (i : I) (u) (hu : u ∈ a.ball) (x) (hx : x ∈ ball (0:C2) (1/4)) :
      i.raw u x ∈ cthickening ρ (unitRegion (a.H 0 0)) ∧
        i.frame u x ∈ cthickening ρ (unitRegion (a.H 0 0)) := by
    have m := i.frame_region hu hx
    refine ⟨mem_cthickening_of_dist_le _ _ _ _ m ?_,
      mem_cthickening_of_dist_le _ _ _ _ m (by simpa using rp.le)⟩
    have f : |B 0 0| * i.z.a^2 < ρ :=
      h (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos i.z.ha]
                                   exact i.upper.trans_le (min_le_right _ _)))
    rw [dist_eq_norm]
    exact ((b (i.extend (min_le_left _ _))).value hu hx).trans
      ((mul_le_mul (le_abs_self _) i.wt_le i.wt_pos.le (abs_nonneg _)).trans f.le)
  exact ⟨ε,lt_min ep hr,d,fun i u hu x hx => near (mem i u hu x hx).1,
    (GluingChart.raw_jets d).gap (GluingChart.frame_jets a ε) d isOpen_ball
      GluingChart.wt_pos (cp.cthickening (r:=ρ)) (fun _ hx => (near hx).entries_smooth) mem⟩

def GluingChart.tripleError (i : GluingChart a ε) (u : Labels) :=
  (i.raw u - i.frame u) ∘ modeContraction

def GluingChart.metricError (i : GluingChart a ε) (u : Labels) :=
  (metricEntries ∘ i.raw u - metricEntries ∘ i.frame u) ∘ modeContraction

theorem GluingEstimate.mixed (e : GluingEstimate a ε)
    (n k : ℕ) {r : ℝ} (hr : r ≤ 1/4) :
    MixedInteriorBounds (fun _ : GluingChart a ε => a.ball)
      GluingChart.wt GluingChart.tripleError n k r ∧
    MixedInteriorBounds (fun _ : GluingChart a ε => a.ball)
      GluingChart.wt GluingChart.metricError n k r := by
  have lift (u : Labels) (x : C2) :
      ContDiffAt ℝ ∞ (fun t : Labels × C2 => (t.1,modeContraction t.2)) (u,x) :=
    contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd)
  constructor
  · refine (e.triple.contract isOpen_ball).mixed isOpen_ball (convex_ball _ _) GluingChart.wt_pos ?_ n k hr
    intro i u hu x hx
    exact ((i.raw_regular hu _).sub (i.frame_regular hu (modeContraction_self hx))).comp (u,x) (lift u x)
  · refine (e.metric.contract isOpen_ball).mixed isOpen_ball (convex_ball _ _) GluingChart.wt_pos ?_ n k hr
    intro i u hu x hx
    have sm := (e.definite i u hu _ (modeContraction_inside hx)).entries_smooth
    have df := (unitRegion_unit (i.frame_region hu (modeContraction_inside hx))).definite.entries_smooth
    exact ((sm.comp (f:=uncurry i.raw) (u,modeContraction x) (i.raw_regular hu _)).sub
      (df.comp (f:=uncurry i.frame) (u,modeContraction x) (i.frame_regular hu (modeContraction_self hx)))).comp (u,x) (lift u x)


variable {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

structure GluingFamily (a : ModeConstants c C) (ε : ℝ) (p : Labels) (s : Labels → ModeSlice P R)
    : Prop extends ControlledModes a p s where
  central : ∀ b, magnitude (p b) ∈ Icc c C
  small : R^8 ≤ coreRadius ∧ R^8 ≤ relativeFloor c
  upper : R^8 < ε

theorem GluingFamily.at_point (h : GluingFamily a ε p s) (y : Resolved) :
    ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
      z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width a.θ ∧ z.site.active z.M.collarAtlas :=
  h.cover y

def GluingFamily.chart (h : GluingFamily a ε p s)
    (z : ScaleChart (relativeFloor c) (shiftFactor c C))
    (za : z.a = R^8) (hm : z.M.atlas = P) (w : z.width a.θ) (ac : z.site.active z.M.collarAtlas) :
    GluingChart a ε :=
  ⟨P,R,p,s,z,h.central,h.toControlledModes,by rw [ScaleChart.small,za];exact h.small,
    za.trans_lt h.upper,za,hm,w,ac⟩

theorem GluingFamily.scale (h : GluingFamily a ε p s) : R^8 ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos (s 0).pos _,h.small.1.trans core_le_one⟩

theorem prescribed_gluing_family (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ModeConstants c C, ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ GluingEstimate a ε ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R), GluingFamily a ε p s := by
  obtain ⟨a,ρ,hρ,g⟩ := controlled_mode_family hc hC
  obtain ⟨ε,ep,e⟩ := gluing_estimate a hC
  have fp := relativeFloor_pos hc
  have cp : 0 < coreRadius := coreRadius_pos
  refine ⟨a,ε,min ρ (min ε (min coreRadius (relativeFloor c))),ep,by positivity,e,?_⟩
  intro R hr p band
  obtain ⟨r,re,rc,rf⟩ : R < ρ ∧ R < ε ∧ R < coreRadius ∧ R < relativeFloor c := by
    simpa only [lt_min_iff] using hr.2
  obtain ⟨P,s,h⟩ := g R ⟨hr.1,r⟩ p band
  have ra : R^8 ≤ R := pow_le_of_le_one hr.1.le (rc.le.trans core_le_one) (by decide)
  exact ⟨P,s,h,band,⟨ra.trans rc.le,ra.trans rf.le⟩,ra.trans_lt re⟩

end Ricci5.Kummer.Forms.IndependentMarking
