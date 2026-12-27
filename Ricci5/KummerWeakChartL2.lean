import Ricci5.KummerWeakChartSystem

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Local square integrability of the chart covector, including charts meeting
the exceptional locus, and the four transposed equations on every patch. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def ChartLocallyL2 (a : RealCovector) : Prop :=
  ∀ (i : ChartIndex) [Nonempty i.domain] (K : Set C2), IsCompact K → K ⊆ i.chart.target →
    MemLp (covChart a i) 2 (windowHaar.restrict K)

theorem smooth_chart_Lp {a : RealCovector} (ha : SmoothCovector a)
    (i : ChartIndex) [Nonempty i.domain] {K : Set C2} (hk : IsCompact K)
    (hi : K ⊆ i.chart.target) (p : ENNReal) :
    MemLp (covChart a i) p (windowHaar.restrict K) := by
  have : IsFiniteMeasure (windowHaar.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have c : ContinuousOn (covChart a i) K := by
    intro x hx
    let t : i.domain := ⟨x,i.chart_target ▸ hi hx⟩
    exact (ha (i.atParam t)).continuousAt.continuousWithinAt
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn c
  exact MemLp.of_bound (c.aestronglyMeasurable hk.measurableSet) B
    (ae_restrict_of_forall_mem hk.measurableSet hb)

theorem weakForm_in_frame (P : BackgroundScale) {S : Finset Probe}
    (w : ↥S → Lp ℝ 2 flatMeasure) {z : Resolved} (F : SurfaceFrame z) :
    (∑ j : ↥S, w j (F.chart.symm F.parameter.val) •
      covChart (scalarDifferential P j.val.val) F.index F.parameter.val) =
      covChart (weakForm P w) F.index F.parameter.val := by
  rw [frame_inverse_parameter]
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.sum_apply,smul_apply,covChart_eval,weakForm]

theorem weakProduct_L2 (P : BackgroundScale) (w : Lp ℝ 2 flatMeasure)
    (j : Probe) (i : ChartIndex) [Nonempty i.domain] {K : Set C2}
    (hk : IsCompact K) (hi : K ⊆ i.chart.target) :
    MemLp (fun x => w (i.chart.symm x) • covChart (scalarDifferential P j.val) i x)
      2 (windowHaar.restrict K) := by
  have hw : MemLp (fun x => w (i.chart.symm x)) 2 (windowHaar.restrict K) :=
    (local_L2_coefficient i w).mono_measure (Measure.restrict_mono hi le_rfl)
  have hb := smooth_chart_Lp (scalarDifferential_smooth P j.property) i hk hi ⊤
  exact hw.smul hb

theorem weakForm_local_L2 (P : BackgroundScale) {S : Finset Probe}
    (w : ↥S → Lp ℝ 2 flatMeasure) : ChartLocallyL2 (weakForm P w) := by
  intro i inst K hk hi
  let U (j : ↥S) (x : C2) := w j (i.chart.symm x) •
    covChart (scalarDifferential P j.val.val) i x
  have hu (j : ↥S) : MemLp (U j) 2 (windowHaar.restrict K) :=
    weakProduct_L2 P (w j) j.val i hk hi
  have e : (fun x => ∑ j : ↥S, U j x) =ᵐ[windowHaar.restrict K] covChart (weakForm P w) i := by
    apply ae_restrict_of_forall_mem hk.measurableSet
    intro x hx
    let t : i.domain := ⟨x,i.chart_target ▸ hi hx⟩
    exact weakForm_in_frame P w (i.atParam t)
  exact (memLp_congr_ae e).mp (memLp_finsetSum (f:=U) Finset.univ fun j _ => hu j)

theorem ChartLocallyL2.sub_smooth {a b : RealCovector} (ha : ChartLocallyL2 a)
    (hb : SmoothCovector b) : ChartLocallyL2 (a-b) := by
  intro i inst K hk hi
  have e : covChart (a-b) i = covChart a i - covChart b i := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    by_cases h : x ∈ i.domain
    · simp [covChart,h]
    simp [covChart,h]
  rw [e]
  exact (ha i K hk hi).sub (smooth_chart_Lp hb i hk hi 2)

def ChartSystem (M : IndependentMarking) (g : GaugeMetric) (a : RealCovector)
    (f : Resolved → ℝ) (u : Resolved → Period) (c : ℝ) (v : Period) : Prop :=
  ChartLocallyL2 a ∧
  ∀ {y : Resolved} (F : SurfaceFrame y) [Nonempty F.index.domain],
    M.ChartWeakIdentity F.index (fun z => (f z - c) * M.volumeFactor z)
      (chartFluxPair (M.dualFlux g a) F.index) ∧
    ∀ k, M.ChartWeakIdentity F.index (fun z => -(u - M.basisTerm v) z k)
      (M.chartWedgePair a k F.index)

theorem weak_augmented_charts (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃ a : RealCovector,
      M.WeakAugmented g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧
      M.ChartSystem g a f u (M.scalarCoeff f) (harmonicCoeff p u) := by
  obtain ⟨S,w,r,eq⟩ := M.weak_augmented_solve h hp g gap hf hu
  refine ⟨_,eq,(weakForm_local_L2 M.atlas w).sub_smooth
    (scalarDifferential_smooth M.atlas r.property),?_⟩
  intro y F inst
  have cq : Continuous (fun z => (f z - M.scalarCoeff f) * M.volumeFactor z) :=
    (hf.continuous.sub continuous_const).mul
      (M.volumeFactor_smooth h).continuous
  have sm : SmoothRows (u - M.basisTerm (harmonicCoeff p u)) :=
    fun i => (hu i).sub (M.basisTerm_smooth h _ i)
  exact ⟨M.scalar_to_chart eq.1 cq F,fun k => M.row_to_chart eq.2 sm k F⟩

end Ricci5.Kummer.Forms.IndependentMarking
