import Ricci5.KummerAdditiveChartDecay
import Ricci5.KummerDirectionalOscillation
import Ricci5.KummerTipBianchiRate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All mixed derivatives of the genuine metric rate entering the
Bianchi equation. Spatial oscillations retain fourth-order decay
on each fixed patch, also for directions coupling distinct tips. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 2800000 in
theorem additive_rate_box {m δ α : ℝ} (hm : 0 < m) (hd : 0 < δ)
    (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ h : Tip → ℝ, ‖h‖ ≤ 1 →
      ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) → ∀ y i j,
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedFDeriv ℝ n (fun v =>
            tipMetricRate P p (additiveFactor m P) (additiveScales m P) v h y x i j) u d)
          (D n * (P.a / radiusAt P.a y)^4) := by
  obtain ⟨r,ρ,C,hr,hρ,hC,get⟩ := additive_chart_decay hm hd le
  refine ⟨r,ρ,fun n => C (n+1),hr,hρ,fun n => hC _,?_⟩
  intro P p small valid u hu h hh n d unit y i j
  let f := additiveChartEntry m P p y i j
  let J (x) := iteratedFDeriv ℝ n (fun v => fderiv ℝ (f x) v h) u
  let B := C (n+1) * (P.a / radiusAt P.a y)^4
  have pos : 0 ≤ B := mul_nonneg (hC _).le (by positivity)
  have act (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Tip → ℝ) ℝ) : |L d| ≤ ‖L‖ := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm d).trans (mul_le_of_le_one_right
      (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => unit k)))
  have near := closedBall_subset_ball (x:=(p y).center) (half_lt_self hd)
  have jet := get small valid u hu y i j
  refine ⟨pos,?_,?_⟩
  · intro x hx
    obtain ⟨sm,est⟩ := jet x (near hx)
    exact (act (J x)).trans ((directional_jet_le sm hh n).trans
      ((est (n+1)).1 (Nat.succ_pos n)))
  intro x hx z hz
  have size : dist x z ≤ 1 := by
    linarith [dist_triangle_right x z (p y).center,mem_closedBall.mp hx,mem_closedBall.mp hz]
  have pw : dist x z ≤ dist x z ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
  have sh : (δ/2)^α ≤ 1 := Real.rpow_le_one (half_pos hd).le (by linarith) ha.le
  have osc : ‖J x - J z‖ ≤ B * dist x z := by
    unfold B
    rw [mul_assoc]
    exact (directional_oscillation_le (jet x (near hx)).1 (jet z (near hz)).1 hh n).trans
      (((jet x (near hx)).2 (n+1)).2 z (near hz))
  rw [← dist_eq_norm]
  exact (mul_le_of_le_one_left (abs_nonneg _) sh).trans
    ((act (J x - J z)).trans (osc.trans (mul_le_mul_of_nonneg_left pw pos)))

end Ricci5.Kummer.RealGeometry
