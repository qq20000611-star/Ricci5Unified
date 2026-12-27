import Ricci5.KummerChartGaugeBound
import Ricci5.KummerGaugeDerivativeRead

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter jets of the gauge covector and its first spatial derivatives
are readings of the same weighted parameter jets. Thus both have the same
scale decay and Hölder bounds on the half ball. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open LocalMetric (partialDeriv)

theorem gauge_reading_jets {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℝ → V} {u : ℝ} (hw : ContDiffAt ℝ (⊤ : ℕ∞) w u) (L : V →L[ℝ] ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => L (w t)) u ∧
    ∀ n, iteratedDeriv n (fun t => L (w t)) u = L (iteratedDeriv n w u) := by
  refine ⟨L.contDiff.contDiffAt.comp u hw,?_⟩
  intro n
  change iteratedDeriv n (L ∘ w) u = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hw (by simp)]
  rfl

theorem period_gradient_box {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : ℝ → WeightedC2 P p ν α δ} {u : ℝ},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1)) → ∀ y (i j : I),
      (∀ x ∈ closedBall (p y).center (δ/2),
        ContDiffAt ℝ (⊤ : ℕ∞) (fun t => chartGauge (w t) y x j) u ∧
        ContDiffAt ℝ (⊤ : ℕ∞)
          (fun t => partialDeriv (fun z => chartGauge (w t) y z j) i x) u) ∧
      ∀ n, Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedDeriv n (fun t => chartGauge (w t) y x j) u)
          (B n * (P.a / radiusAt P.a y)^(ν+1)) ∧
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedDeriv n
            (fun t => partialDeriv (fun z => chartGauge (w t) y z j) i x) u)
          (B n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨M,_,bound⟩ := chartGauge_bound lo hd
  refine ⟨fun n => 2 * (M * C n), ?_⟩
  intro P p w u hp valid sm jets y i j
  have sub := closedBall_subset_ball (x := (p y).center) (half_lt_self hd)
  have value (x : E) (hx : x ∈ closedBall (p y).center (δ/2)) :=
    gauge_reading_jets sm ((ContinuousLinearMap.proj j : E →L[ℝ] ℝ).comp
      (chartGaugeCLM P (p:=p) ν α y (sub hx)))
  have grad (x : E) (hx : x ∈ closedBall (p y).center (δ/2)) :=
    gauge_reading_jets sm (chartGaugePartialCLM P (p:=p) ν α y (sub hx) i j)
  constructor
  · intro x hx
    refine ⟨(value x hx).1, ?_⟩
    simpa only [chartGaugePartialCLM_apply] using (grad x hx).1
  intro n
  have h := bound hp valid (iteratedDeriv n w u) (jets n) y (δ/2) (half_lt_self hd)
  have hn := (half_pos hd).le
  have z := h.forward_combined hn hn (by linarith) ha hb j
  rw [← mul_assoc 2] at z
  constructor
  · apply z.1.of_eqOn
    intro x hx
    exact ((value x hx).2 n).symm
  · apply (z.2 i).of_eqOn
    intro x hx
    change partialDeriv (fun q => chartGauge (iteratedDeriv n w u) y q j) i x = _
    simpa only [chartGaugePartialCLM_apply] using ((grad x hx).2 n).symm

end Ricci5.Kummer.RealGeometry
