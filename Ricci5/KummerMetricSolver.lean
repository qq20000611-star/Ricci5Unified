import Ricci5.KummerDriftBound
import Ricci5.KummerPhysicalPerturbation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Small changes of the normalized metrics on a fixed Kummer background.
The equation of the resulting solver uses the new rough Laplacian on
each entire open ball, including points outside the smaller test balls. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ s B C K ε : ℝ}
    {m : ChartMetrics}

def MetricEquation (m : ChartMetrics) (u : WeightedC2 P p ν α δ)
    (f : TestSource P ν α) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    roughOne (m y) ((p y).read P ν (WeightedC2.toForm u)) x =
      (p y).read P (ν+2) (TestSource.toForm f) x

theorem RepresentsDrift.chart_iff {A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    (a : RepresentsDrift P p ν α δ m A) (valid : ∀ y, (p y).valid P y δ)
    (f : TestSource P ν α) (u : WeightedC2 P p ν α δ) :
    ChartSolution P p ν δ (WeightedC2.toForm u) (TestSource.toForm (f - A u)) ↔
      MetricEquation m u f := by
  have alg (r q b : E) : r = b - (q-r) ↔ q = b := by
    rw [eq_sub_iff_add_eq,add_comm,sub_add_cancel]
  constructor
  · intro h y x hx
    have e := h.equation y x hx
    rw [map_sub,SchauderPatch.read_sub,Pi.sub_apply,a u y x hx,driftRows,alg] at e
    exact e
  · intro h
    refine ⟨valid,fun y _ hx => u.patch_regular y hx,?_⟩
    intro y x hx
    rw [map_sub,SchauderPatch.read_sub,Pi.sub_apply,a u y x hx,driftRows,alg]
    exact h y x hx

namespace PhysicalSolver

variable (L : PhysicalSolver P ν α δ B)

theorem valid_patch (y : Resolved) : (L.patch y).valid P y δ :=
  ((L.solve_iff 0 _).mpr rfl).valid y

theorem metric_solve_iff {A : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α}
    (a : RepresentsDrift P L.patch ν α δ m A) (small : ‖A‖ * B ≤ 1/2)
    (f : TestSource P ν α) (u : WeightedC2 P L.patch ν α δ) :
    MetricEquation m u f ↔ u = L.perturbed A f :=
  (a.chart_iff L.valid_patch f u).symm.trans (L.perturbed_iff small f u)

theorem metric_inverse_of_comparison (hd : 0 < δ) (hs : 0 < s) (lt : s < δ) (le : s ≤ 1)
    (ha : 0 < α) (hb : α < 1) (hc : 0 ≤ C) (cmp : PatchComparison P L.patch ν α s C)
    (he : 0 ≤ ε) (hk : 0 ≤ K) (h : MetricControl P L.patch α s ε K m)
    (law : DriftCompatible P L.patch ν α δ m) (small : C * driftCost K * ε * B ≤ 1/2) :
    ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
      ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ 2*B^2 * (C * driftCost K * ε) ∧
      ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨A,b,a⟩ := h.bounded L.valid_patch hd hs lt le ha hb he hk hc cmp law
  have size := (mul_le_mul_of_nonneg_right b L.nonneg).trans small
  obtain ⟨first,second⟩ := L.perturbed_bound size
  exact ⟨_,first,second.trans (mul_le_mul_of_nonneg_left b (by positivity)),
    L.metric_solve_iff a size⟩

/-- The constant is chosen before either the perturbed charts or the data. -/
theorem metric_inverse (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {m : ChartMetrics}, 0 ≤ ε → 0 ≤ K →
      MetricControl P L.patch α (δ/2) ε K m → DriftCompatible P L.patch ν α δ m →
      C * driftCost K * ε * B ≤ 1/2 →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ 2*B^2 * (C * driftCost K * ε) ∧
        ∀ f u, MetricEquation m u f ↔ u = T f := by
  have s := half_pos hd
  have lt := half_lt_self hd
  obtain ⟨C,hC,cmp⟩ := PatchBound.comparison L.valid_patch hd s lo ha hb
  exact ⟨C,hC,fun he hk h law small =>
    L.metric_inverse_of_comparison hd s lt (lt.le.trans le) ha hb hC.le cmp he hk h law small⟩

end PhysicalSolver
end Ricci5.Kummer.RealGeometry
