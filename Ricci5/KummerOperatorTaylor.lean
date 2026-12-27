import Ricci5.KummerPatchDescent
import Ricci5.KummerBoxTaylor
import Ricci5.KummerQuadraticDerivative
import Ricci5.KummerPatchBounds
import Ricci5.KummerPatchReadings
import Ricci5.KummerTestSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same quadratic remainder controls every input with its norm
as a factor, giving differentiability in the operator norm of the full
geometric source space. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ K : ℝ}

set_option maxHeartbeats 1250000 in
theorem patch_operator_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → ℝ → X → PatchRows} {A : ℕ → ℝ → X →L[ℝ] TestSource P ν α}
    (hd : 0 < δ) (comp : PatchComparison P p ν α (δ/2) K) (hk : 0 ≤ K)
    (read : ∀ u n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ,
      (p y).read P (ν+2) (TestSource.toForm (A n b u)) x = F n b u y x)
    (d : ∀ u n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
      HasDerivAt (fun c => F n c u y x j) (F (n+1) b u y x j) b)
    (n : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ u, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y j,
      Box (closedBall (p y).center (δ/2)) (δ/2) α (fun x => F (n+2) b u y x j) (M*‖u‖))
    (b : ℝ) (hb : b ∈ ball (1:ℝ) (1/2)) :
    HasDerivAt (A n) (A (n+1) b) b := by
  apply quadratic_remainder_deriv (M:=K*M)
  filter_upwards [isOpen_ball.mem_nhds hb] with c hc
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖A n c u - A n b u - (c-b) • A (n+1) b u‖ ≤ K*M*‖c-b‖^2*‖u‖
  rw [show K*M*‖c-b‖^2*‖u‖ = K*(M*‖u‖*‖c-b‖^2) by ring,TestSource.norm_le_iff]
  apply comp (by positivity : 0 ≤ M*‖u‖*‖c-b‖^2)
  intro y j
  have sub := closedBall_subset_ball (x:=(p y).center) (half_lt_self hd)
  have est := box_taylor (s:=δ/2) (α:=α) (S:=closedBall (p y).center (δ/2))
    (f:=fun t x => F n t u y x j) (g:=fun t x => F (n+1) t u y x j)
    (h:=fun t x => F (n+2) t u y x j) (half_pos hd).le (mul_nonneg hm (norm_nonneg u)) hb hc
    (fun t ht x hx => d u n t ht y x (sub hx) j)
    (fun t ht x hx => d u (n+1) t ht y x (sub hx) j) (fun t ht => bound u t ht y j)
  apply est.of_eqOn
  intro x hx
  simp only [map_sub,map_smul,SchauderPatch.read_sub,SchauderPatch.read_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,read u n c hc y x (sub hx),read u n b hb y x (sub hx),
    read u (n+1) b hb y x (sub hx)]

end Ricci5.Kummer.RealGeometry
