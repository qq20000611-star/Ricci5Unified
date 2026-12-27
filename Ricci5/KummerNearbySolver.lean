import Ricci5.KummerMetricSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A radius of perturbation from estimates on metric rows. The norm
bound of the solver is uniform, while the admissible radius and the
Lipschitz bound here are allowed to depend on the fixed background. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

structure NearbyMetric (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (α δ ε K : ℝ) (m : ChartMetrics) : Prop where
  regular : ∀ y, ∀ x ∈ ball (p y).center δ, RegularAt (m y) x
  inverse : ∀ y, ∀ x ∈ closedBall (p y).center (δ/2), ∀ i j : I, |(m y x)⁻¹ i j| ≤ K
  reference : ∀ y, ∀ x ∈ closedBall (p y).center (δ/2), ∀ i j : I,
    |((p y).metric P x)⁻¹ i j| ≤ K
  row : ∀ y (i : I), OnBall (fun x j => m y x i j) (p y).center (δ/2) α K
  baseRow : ∀ y (i : I), OnBall (fun x j => (p y).metric P x i j) (p y).center (δ/2) α K
  change : ∀ y (i : I), OnBall (fun x j => m y x i j - (p y).metric P x i j)
    (p y).center (δ/2) α (K*ε)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ B ε K : ℝ}
    {m : ChartMetrics}

theorem NearbyMetric.control (h : NearbyMetric P p α δ ε K m)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1)
    (ha : 0 < α) (hb : α < 1) (he : 0 ≤ ε) :
    MetricControl P p α (δ/2) ε (2*K) m := by
  have lt := half_lt_self hd
  intro y
  exact MetricPair.of_rows (half_pos hd) (lt.le.trans le) ha hb he
    (fun x hx => h.regular y x (closedBall_subset_ball lt hx))
    (fun _ hx => (valid y).regular (closedBall_subset_closedBall lt.le hx))
    (h.inverse y) (h.reference y) (h.row y) (h.baseRow y) (h.change y)

/-- The overlap identity and the metric estimates are tested before
the right-hand side is chosen. The equation and uniqueness hold on
the full atlas of the reference solver. -/
theorem PhysicalSolver.nearby (L : PhysicalSolver P ν α δ B)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1)
    (hk : 0 ≤ K) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
      NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨C,hC,H⟩ := L.metric_inverse lo ha hb hd le
  have hn := L.nonneg
  have dc := driftCost_nonneg (show 0 ≤ 2*K by positivity)
  let a := C * driftCost (2*K) * B
  have a0 : 0 ≤ a := by unfold a; positivity
  refine ⟨(1/2)/(a+1),2*B^2*(C*driftCost (2*K))+1,by positivity,by positivity,?_⟩
  intro e g he small h law
  have size : C * driftCost (2*K) * e * B ≤ 1/2 := by
    rw [show C * driftCost (2*K) * e * B = e*a by unfold a; ring]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he).trans
      ((le_div_iff₀ (by positivity : 0 < a+1)).mp small)
  obtain ⟨T,b,d,eq⟩ := H he (by positivity) (h.control L.valid_patch hd le ha hb he) law size
  refine ⟨T,b,d.trans ?_,eq⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he

theorem cut_nearby_solver (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ K : ℝ, 0 ≤ K → ∃ η M : ℝ, 0 < η ∧ 0 < M ∧
      ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
        NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
        ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
          ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨r,d,c,hr,hd,le,hc,H⟩ := cut_physical_solver lo hi ha hb
  refine ⟨r,d,c,hr,hd,le,hc,?_⟩
  intro P small
  obtain ⟨L⟩ := H P small
  exact ⟨L,fun _ hk => L.nearby lo ha hb hd le hk⟩

end Ricci5.Kummer.RealGeometry
