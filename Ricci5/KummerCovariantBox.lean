import Ricci5.KummerBoxProductJets
import Ricci5.KummerPeriodGammaBox
import Ricci5.KummerPeriodGradientBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the common period interval, differentiate the actual covariant
derivative of the solution. The connection and form vary simultaneously. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open LocalMetric (christoffel partialDeriv)

set_option maxHeartbeats 2600000 in
theorem period_covariant_box {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : ℝ → WeightedC2 P p ν α δ} {u : ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:ℝ) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1)) → ∀ y (i j : I),
      (∀ x ∈ closedBall (p y).center (δ/2), ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => gradOne (areaPath P p (areaCoordinate t) y) (chartGauge (w t) y) x i j) u) ∧
      ∀ n, Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => iteratedDeriv n (fun t =>
          gradOne (areaPath P p (areaCoordinate t) y) (chartGauge (w t) y) x i j) u)
        (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,M,hr,hρ,_,gamma⟩ := period_gamma_box ha hb hd le
  obtain ⟨B,der⟩ := period_gradient_box lo ha hb hd le C
  refine ⟨min r 1,ρ,fun n => B n + 4*(2 * scalarProductCost M B n),lt_min hr one_pos,hρ,?_⟩
  intro P p w u sm valid hit hw bound y i j
  have sc : SmallScale P r := ⟨sm.1.trans_le (min_le_left _ _),
    sm.2.1.trans_le (min_le_left _ _),sm.2.2.trans_le (min_le_left _ _)⟩
  have d := der (sm.1.le.trans (min_le_right _ _)) valid hw bound y
  have g := gamma sc valid u hit y
  let U := closedBall (p y).center (δ/2)
  let z := (P.a / radiusAt P.a y)^(ν+1)
  let A (l : I) (t : ℝ) (x : E) := christoffel (areaPath P p (areaCoordinate t) y) x l i j
  let b (l : I) (t : ℝ) (x : E) := chartGauge (w t) y x l
  let L (x : E) (t : ℝ) := partialDeriv (fun a => chartGauge (w t) y a j) i x
  let F (l : I) (x : E) (t : ℝ) := A l t x * b l t x
  have sf (l : I) (x : E) (h : x ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) (F l x) u :=
    ((g l i j).1 x h).mul ((d i l).1 x h).1
  have ss (x : E) (h : x ∈ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun t => ∑ l, F l x t) u :=
    ContDiffAt.sum fun l _ => sf l x h
  have sl (x : E) (h : x ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) (L x) u := ((d i j).1 x h).2
  refine ⟨fun x h => (sl x h).sub (ss x h),?_⟩
  intro n
  have h (l : I) : Box U (δ/2) α (fun x => iteratedDeriv n (F l x) u)
      (2 * scalarProductCost M B n * z) :=
    box_product_jet (f:=A l) (g:=b l) (half_pos hd).le (g l i j).1
      (fun x hx => ((d i l).1 x hx).1) (g l i j).2 (fun k => ((d i l).2 k).1) n
  rw [add_mul,mul_assoc 4]
  apply (((d i j).2 n).2.sub (Box.sum h (half_pos hd).le) (half_pos hd).le).of_eqOn
  intro x hx
  change iteratedDeriv n (L x) u - (∑ l, iteratedDeriv n (F l x) u) =
    iteratedDeriv n (L x - fun t => ∑ l, F l x t) u
  rw [iteratedDeriv_sub ((sl x hx).of_le (by simp)) ((ss x hx).of_le (by simp)),
    iteratedDeriv_fun_sum (f:=fun l => F l x) (fun l _ => (sf l x hx).of_le (by simp))]

end Ricci5.Kummer.RealGeometry
