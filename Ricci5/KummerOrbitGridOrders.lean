import Ricci5.KummerOrbitGridPositive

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
local instance instGridOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D G W C L : ℝ} {p : Labels}
    {s : Labels → ModeSlice P R} {S : Set Labels} {B K N : ℕ → ℝ}
    {b : ModeSite}

/-- Uniform operator norms for every Fréchet derivative in relative parameters.
The difference of the two representatives retains the factor a². -/
def ModeWindowOrders (s : Labels → ModeSlice P R) (S : Set Labels)
    (b : ModeSite) (K N : ℕ → ℝ) : Prop :=
  ∀ i : Tip, ∃ X Y : Labels → b.formsL2,
    ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
    ∀ v ∈ S, b.stores (s v).M ((s v).harmonic i) (X v) ∧
      b.stores (s v).M ((s v).negative i) (Y v) ∧
      ∀ n, ‖iteratedFDeriv ℝ n X v‖ ≤ K n ∧
        ‖iteratedFDeriv ℝ n Y v‖ ≤ K n + (R^8)^2 * N n ∧
        ‖iteratedFDeriv ℝ n (X-Y) v‖ ≤ (R^8)^2 * N n

theorem ModeWindowOrders.first (h : ModeWindowOrders s S b K N)
    (op : IsOpen S) (hr : R ≤ 1) (np : 0 ≤ N 1) :
    ModeWindowRegular s S b (K 1) (N 1) := by
  intro i
  obtain ⟨X,Y,cx,cy,bd⟩ := h i
  refine ⟨X,Y,cx,cy,?_⟩
  intro x hx
  obtain ⟨a,c,k⟩ := bd x hx
  obtain ⟨e,f,g⟩ := k 1
  rw [norm_iteratedFDeriv_one] at e f g
  rw [fderiv_sub ((cx.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((cy.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))] at g
  have hp := (s x).pos
  exact ⟨a,c,e,f.trans (add_le_add le_rfl (mul_le_of_le_one_left np
    (pow_le_one₀ (pow_pos hp 8).le (pow_le_one₀ hp.le hr)))),g⟩

def gridHarmonicCost (B : ℕ → ℝ) (C G W : ℝ) (n : ℕ) :=
  Real.sqrt (W * harmonicGridCost C (gridRowRate B G) n)

theorem SiteJetBound.window_orders (h : SiteJetBound ModeSlice.onSite s S m D B)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D)
    (wp : 0 < W) (ctrl : ∀ v ∈ S, b.controls (s v) W) (act : ∀ v ∈ S, b.active (s v).M)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C)
    (sm : b.smoothTriple s S) (harm : SmoothHarmonicWindow s S b) :
    ModeWindowOrders s S b (gridHarmonicCost B C G W) (gridPositiveCost B C G W) := by
  have rate := h.operator op cv bp gp g band
  have neg := harm.negative op act sm (ModeSlice.moment_smooth per)
  intro i
  obtain ⟨X,cx,sx⟩ := harm i
  obtain ⟨Y,cy,sy⟩ := neg i
  refine ⟨X,Y,cx,cy,?_⟩
  intro u hu
  refine ⟨sx u,sy u hu,?_⟩
  intro n
  have k := harmonic_window_iterated op rate wp ctrl per hr size i cx (fun x _ => sx x) hu n
  have z : ‖iteratedFDeriv ℝ n (X-Y) u‖ ≤ (R^8)^2 * gridPositiveCost B C G W n := by
    apply grid_frechet_bound ((cx.sub cy).contDiffAt (op.mem_nhds hu))
    intro l sh len
    apply modeDelta_jet op (cx.sub cy) hu sh
    intro r grid rl
    apply window_bound (mul_nonneg (sq_nonneg _) (gridPositiveCost_nonneg _ _ _ _ _))
    have e := grid.window (b:=b) (X:=fun x => X x - Y x) (F:=fun x => b.positive (s x) i)
      (fun x hx => ModeSite.stores.positive (act x hx) i (sx x) (sy x hx))
    filter_upwards [e,ae_restrict_mem b.open_window.measurableSet] with y ey hy
    rw [ey,←len,←rl]
    exact h.positive op cv bp gp g band wp ctrl act per size i grid (b.window_region hy).2
  refine ⟨k,?_,z⟩
  rw [iteratedFDeriv_sub_apply ((cx.contDiffAt (op.mem_nhds hu)).of_le (by simp))
    ((cy.contDiffAt (op.mem_nhds hu)).of_le (by simp))] at z
  rw [norm_sub_rev] at z
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add z k).trans_eq (add_comm _ _))

end Ricci5.Kummer.Forms.IndependentMarking
