import Ricci5.KummerOrbitGridErrorWindow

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
local instance instComparisonOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} {S : Set Labels} {s : Labels → ModeSlice P R}
    {K N E : ℕ → ℝ} {b : ModeSite}

theorem ModeSite.stores.comparison {t : ModeSlice P R} {i : Tip} {X Y : b.formsL2}
    (e : b.stores t.M (t.error i) X) (h : b.stores t.M (t.harmonic i) Y) :
    b.stores t.M (t.M.comparisonField i) (X+Y) := by
  have k : ∀ᵐ y ∂b.windowMeasure, t.harmonic i y = t.M.representativeField i (t.X i) y :=
    ae_restrict_of_ae (t.data.full i).in_frame
  filter_upwards [e.add h,k,ae_restrict_mem b.open_window.measurableSet] with y eq hy m
  rw [eq]
  unfold ModeSite.read zoomField
  rw [show b.i.chart.symm (zoom b.o b.r b.t (b.coord y)) = y from b.point_coord (b.window_region m),
    Pi.add_apply,hy,ModeSlice.error,comparisonError,Pi.sub_apply,sub_add_cancel]

/-- A common choice of window representatives for α, H and Ω, with uniform
bounds on all relative derivatives of both comparison errors. -/
def ComparisonWindowOrders (s : Labels → ModeSlice P R) (S : Set Labels) (b : ModeSite)
    (K N E : ℕ → ℝ) : Prop :=
  ∀ i : Tip, ∃ A X Y : Labels → b.formsL2,
    ContDiffOn ℝ ∞ A S ∧ ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
    ∀ v ∈ S, b.stores (s v).M ((s v).M.comparisonField i) (A v) ∧
      b.stores (s v).M ((s v).harmonic i) (X v) ∧
      b.stores (s v).M ((s v).negative i) (Y v) ∧
      ∀ n, ‖iteratedFDeriv ℝ n X v‖ ≤ K n ∧
        ‖iteratedFDeriv ℝ n Y v‖ ≤ K n + (R^8)^2 * N n ∧
        ‖iteratedFDeriv ℝ n (X-Y) v‖ ≤ (R^8)^2 * N n ∧
        ‖iteratedFDeriv ℝ n (A-X) v‖ ≤ (R^8)^2 * E n ∧
        ‖iteratedFDeriv ℝ n (A-Y) v‖ ≤ (R^8)^2 * (E n + N n)

theorem ModeWindowOrders.comparison (h : ModeWindowOrders s S b K N)
    (e : ErrorWindowOrders s S b E) (op : IsOpen S) :
    ComparisonWindowOrders s S b K N E := by
  intro i
  obtain ⟨X,Y,cx,cy,bd⟩ := h i
  obtain ⟨V,cv,err⟩ := e i
  refine ⟨V+X,X,Y,cv.add cx,cx,cy,?_⟩
  intro v hv
  obtain ⟨sx,sy,k⟩ := bd v hv
  obtain ⟨sv,w⟩ := err v hv
  refine ⟨sv.comparison sx,sx,sy,?_⟩
  intro n
  obtain ⟨a,b,c⟩ := k n
  refine ⟨a,b,c,by rw [add_sub_cancel_right]; exact w n,?_⟩
  rw [add_sub_assoc,iteratedFDeriv_add_apply (g:=X-Y) ((cv.contDiffAt (op.mem_nhds hv)).of_le (by simp))
    (((cx.sub cy).contDiffAt (op.mem_nhds hv)).of_le (by simp)),mul_add]
  exact (norm_add_le _ _).trans (add_le_add (w n) c)

end Ricci5.Kummer.Forms.IndependentMarking
