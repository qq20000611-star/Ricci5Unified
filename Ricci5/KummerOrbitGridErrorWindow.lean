import Ricci5.KummerOrbitGridRegular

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
local instance instGridErrorWindowTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R G : ℝ} {S : Set Labels} {s : Labels → ModeSlice P R}
    {B : ℕ → ℝ} (b : ModeSite)

theorem ModeSite.store_comparison (s : ModeSlice P R) (a : Tip) :
    ∃ X, b.stores s.M (s.M.comparisonField a) X := by
  let _ := two_finite
  have c : ContinuousOn (b.read s.M (s.M.comparisonField a)) modeBall :=
    (b.read_regular (comparison_probe (s.shell a)).1).congr (b.comparison_read s.M a)
  let f := fun y => b.read s.M (s.M.comparisonField a) (b.coord y)
  have cv : ContinuousOn f b.window := c.comp
    (fun _ hy => (b.coord_continuous (b.window_region hy)).continuousWithinAt)
    (fun _ hy => (b.window_region hy).2)
  obtain ⟨L,bd⟩ := (isCompact_closedBall (0:C2) (1/4)).exists_bound_of_continuousOn
    (c.mono modeDisk_sub)
  have m : MemLp f 2 b.windowMeasure := by
    apply (memLp_const (μ:=b.windowMeasure) L).mono
      (cv.aestronglyMeasurable b.open_window.measurableSet)
    filter_upwards [ae_restrict_mem b.open_window.measurableSet] with y hy
    exact (bd _ (ball_subset_closedBall hy.2)).trans (Real.le_norm_self _)
  exact ⟨_,m.coeFn_toLp⟩

theorem ModeSite.store_error (t : ModeSlice P R) (i : Tip) :
    ∃ X, b.stores t.M (t.error i) X := by
  obtain ⟨X,hx⟩ := b.store_comparison t i
  obtain ⟨Y,hy⟩ := b.store_harmonic t i
  refine ⟨X-Y,?_⟩
  have e : ∀ᵐ y ∂b.windowMeasure, t.harmonic i y = t.M.representativeField i (t.X i) y :=
    ae_restrict_of_ae (t.data.full i).in_frame
  filter_upwards [hx.sub hy,e,ae_restrict_mem b.open_window.measurableSet] with y h k m
  rw [h]
  unfold ModeSite.read zoomField
  rw [show b.i.chart.symm (zoom b.o b.r b.t (b.coord y)) = y from b.point_coord (b.window_region m),
    Pi.sub_apply,k]
  rfl

variable {b}

def ErrorGridBound (s : Labels → ModeSlice P R) (S : Set Labels) (B : ℕ → ℝ) : Prop :=
  ∀ l u, ModeGrid S l u → ∀ i,
    ModeEnergyBound (s u) (modeDelta l (fun x => (s x).error i) u) (B l.length * (R^8)^4)

def ErrorWindowOrders (s : Labels → ModeSlice P R) (S : Set Labels) (b : ModeSite) (N : ℕ → ℝ) :
    Prop :=
  ∀ i : Tip, ∃ X : Labels → b.formsL2, ContDiffOn ℝ ∞ X S ∧
    ∀ u ∈ S, b.stores (s u).M ((s u).error i) (X u) ∧
      ∀ n, ‖iteratedFDeriv ℝ n X u‖ ≤ (R^8)^2 * N n

theorem ErrorGridBound.window (h : ErrorGridBound s S B) (op : IsOpen S)
    (gp : 0 < G) (ctrl : ∀ x ∈ S, b.controls (s x) G) :
    ErrorWindowOrders s S b (fun n => Real.sqrt (G * B n)) := by
  let _ := two_finite
  intro i
  choose X st using fun x => b.store_error (s x) i
  have k (l : List ModeIncrement) (u) (g : ModeGrid S l u) :
      ‖modeDelta l X u‖ ≤ (R^8)^2 * Real.sqrt (G * B l.length) := by
    have q := (ctrl u g.base).energy_bound gp (ModeSite.stores.delta
      (fun x _ => (st x).change ((s x).same_atlas (s u))) g) (h l u g i)
    rw [←mul_assoc,mul_comm (G * _),show (R^8)^4 = ((R^8)^2)^2 by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)] at q
    exact q
  have a : GridRegular X S := by
    intro n
    refine ⟨(R^8)^2 * Real.sqrt (G * B n),by positivity,?_⟩
    intro l len u grid
    rw [←len]
    exact k l u grid
  have sm := a.smooth op
  refine ⟨X,sm,fun u hu => ⟨st u,?_⟩⟩
  intro n
  apply grid_frechet_bound (sm.contDiffAt (op.mem_nhds hu))
  intro l sh len
  apply modeDelta_jet op sm hu sh
  intro r grid rl
  rw [←len,←rl]
  exact k r u grid

end Ricci5.Kummer.Forms.IndependentMarking
