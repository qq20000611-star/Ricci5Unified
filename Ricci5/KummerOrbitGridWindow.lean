import Ricci5.KummerOrbitGridOperator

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
local instance instGridWindowTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R G L C : ℝ} {p u : Labels}
  {S : Set Labels} {s : Labels → ModeSlice P R} {b : ModeSite} {M : IndependentMarking}

theorem ModeSite.stores.delta {V : Labels → Resolved → Two} {X : Labels → b.formsL2}
    (stored : ∀ x ∈ S, b.stores M (V x) (X x))
    {l : List ModeIncrement} (g : ModeGrid S l u) :
    b.stores M (modeDelta l V u) (modeDelta l X u) := by
  induction l generalizing S V X with
  | nil => exact stored u g.base
  | cons w l ih =>
    apply ih (S:=w.domain S) (V:=w.diff V) (X:=w.diff X) _ g
    exact fun x hx => ((stored _ hx.2).sub (stored _ hx.1)).smul _

theorem ModeSite.controls.energy_bound {t : ModeSlice P R} {V : Resolved → Two}
    {X : b.formsL2} {H : ℝ} (ctrl : b.controls t G) (gp : 0 < G)
    (stored : b.stores t.M V X) (mass : ModeEnergyBound t V H) :
    ‖X‖ ≤ Real.sqrt (G * H) := by
  apply Real.le_sqrt_of_sq_le
  rw [window_ltwo_norm]
  have j := setIntegral_le_integral (s:=b.window) (mass.1.const_mul G)
    (Eventually.of_forall fun y => mul_nonneg gp.le (t.energy_nonneg _ y))
  apply le_trans _ (j.trans _)
  · apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num)) (mass.1.const_mul G).restrict
    filter_upwards [stored,ae_restrict_mem b.open_window.measurableSet] with y eq my
    rw [eq]
    have r := ctrl V _ (b.window_region my).2
    rw [b.point_coord (b.window_region my)] at r
    exact r
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left mass.2 gp.le

def harmonicGridCost (C : ℝ) (B : ℕ → ℝ) :=
  gridEnergyCost (harmonicMassLimit C) B (fun _ => 3/4)

theorem harmonic_window_jets {B : ℕ → ℝ} (op : IsOpen S)
    (rate : GridOperatorBound s S B) (gp : 0 < G)
    (ctrl : ∀ x ∈ S, b.controls (s x) G)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C)
    (i : Tip) {X : Labels → b.formsL2} (cx : ContDiffOn ℝ ∞ X S)
    (st : ∀ x ∈ S, b.stores (s x).M ((s x).harmonic i) (X x))
    (hu : u ∈ S) (l : List Labels) (sh : ShortLabels l) :
    ‖labelJet l X u‖ ≤ Real.sqrt (G * harmonicGridCost C B l.length) := by
  apply modeDelta_jet op cx hu sh
  intro q grid len
  have data := grid_harmonic rate per hr size i grid
  rw [len] at data
  exact (ctrl _ hu).energy_bound gp (ModeSite.stores.delta
    (fun x hx => (st x hx).change ((s x).same_atlas (s u))) grid) data

end Ricci5.Kummer.Forms.IndependentMarking
