import Ricci5.KummerPatchDescent
import Ricci5.KummerBoxTaylor
import Ricci5.KummerQuadraticDerivative
import Ricci5.KummerPatchBounds
import Ricci5.KummerPatchReadings
import Ricci5.KummerTestSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform Taylor remainders in the full test-source norm. A fixed
chart comparison transfers both the sup and the oscillation estimates
before passing to the derivative in the normed space. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ K : ℝ}

set_option maxHeartbeats 1250000 in
theorem patch_source_deriv {F : ℕ → ℝ → PatchRows} {f : ℕ → ℝ → TestSource P ν α}
    (hd : 0 < δ) (comp : PatchComparison P p ν α (δ/2) K)
    (read : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ,
      (p y).read P (ν+2) (TestSource.toForm (f n b)) x = F n b y x)
    (d : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
      HasDerivAt (fun c => F n c y x j) (F (n+1) b y x j) b)
    (n : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ b ∈ ball (1:ℝ) (1/2), ∀ y j,
      Box (closedBall (p y).center (δ/2)) (δ/2) α (fun x => F (n+2) b y x j) M)
    (b : ℝ) (hb : b ∈ ball (1:ℝ) (1/2)) :
    HasDerivAt (f n) (f (n+1) b) b := by
  apply quadratic_remainder_deriv (M:=K*M)
  filter_upwards [isOpen_ball.mem_nhds hb] with c hc
  rw [mul_assoc K,TestSource.norm_le_iff]
  apply comp (by positivity : 0 ≤ M*‖c-b‖^2)
  intro y j
  have sub := closedBall_subset_ball (x:=(p y).center) (half_lt_self hd)
  have est := box_taylor (s:=δ/2) (α:=α) (S:=closedBall (p y).center (δ/2))
    (f:=fun t x => F n t y x j) (g:=fun t x => F (n+1) t y x j)
    (h:=fun t x => F (n+2) t y x j) (half_pos hd).le hm hb hc
    (fun t ht x hx => d n t ht y x (sub hx) j)
    (fun t ht x hx => d (n+1) t ht y x (sub hx) j) (fun t ht => bound t ht y j)
  apply est.of_eqOn
  intro x hx
  simp only [map_sub,map_smul,SchauderPatch.read_sub,SchauderPatch.read_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,read n c hc y x (sub hx),read n b hb y x (sub hx),
    read (n+1) b hb y x (sub hx)]

end Ricci5.Kummer.RealGeometry
