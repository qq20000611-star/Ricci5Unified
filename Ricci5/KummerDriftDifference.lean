import Ricci5.KummerDriftBound
import Ricci5.KummerPhysicalPerturbation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Stability of the drift and the solution operator under a change of
metric. Subtraction cancels the common background rough Laplacian. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ s ε K C B : ℝ} {m n : ChartMetrics}

theorem RepresentsDrift.difference {A D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    (a : RepresentsDrift P p ν α δ m A) (b : RepresentsDrift P p ν α δ n D)
    (pair : ∀ y, MetricPair (m y) (n y) (closedBall (p y).center s) s α ε K)
    (cmp : PatchComparison P p ν α s C) (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ ε)
    (hs : 0 < s) (lt : s < δ) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1) :
    ‖A - D‖ ≤ C * driftCost K * ε := by
  have nn := driftCost_nonneg hk
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [sub_apply,TestSource.norm_le_iff,map_sub,mul_assoc C,mul_assoc C]
  apply cmp (by positivity)
  intro y j
  have h := pair y
  apply (h.connection.rough_difference (u.bound.localBound y s lt) hs le ha hb
    h.regLeft h.regRight j).of_eqOn
  intro x hx
  have inside := closedBall_subset_ball lt hx
  simp only [SchauderPatch.read_sub,Pi.sub_apply,a u y x inside,b u y x inside,
    driftRows,sub_sub_sub_cancel_right]

theorem PhysicalSolver.metric_lipschitz (L : PhysicalSolver P ν α δ B)
    {A D : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α}
    (a : RepresentsDrift P L.patch ν α δ m A) (b : RepresentsDrift P L.patch ν α δ n D)
    (pair : ∀ y, MetricPair (m y) (n y) (closedBall (L.patch y).center s) s α ε K)
    (cmp : PatchComparison P L.patch ν α s C) (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ ε)
    (hs : 0 < s) (lt : s < δ) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (small : ‖A‖ * B ≤ 1/2) (small' : ‖D‖ * B ≤ 1/2) :
    ‖L.perturbed A - L.perturbed D‖ ≤ 4 * B^2 * (C * driftCost K * ε) :=
  (L.perturbation_lipschitz small small').trans (mul_le_mul_of_nonneg_left
    (a.difference b pair cmp hc hk he hs lt le ha hb) (by positivity))

end Ricci5.Kummer.RealGeometry
