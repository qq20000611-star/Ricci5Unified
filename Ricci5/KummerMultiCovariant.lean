import Ricci5.KummerMultiBoxProduct
import Ricci5.KummerMultiGammaBox
import Ricci5.KummerMultiGradientBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The connection and the solution vary together with all sixteen
additive periods. Each mixed derivative of their covariant gradient
retains the normalized weight of the one-form. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice
open LocalMetric (christoffel partialDeriv)

set_option maxHeartbeats 2600000 in
theorem multi_covariant_box {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:Tip → ℝ) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1)) → ∀ y (i j : I),
      (∀ x ∈ closedBall (p y).center (δ/2), ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => gradOne (tipwisePath P p (additiveScales m P t) y)
          (chartGauge (w t) y) x i j) u) ∧
      ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) →
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedFDeriv ℝ n (fun t =>
            gradOne (tipwisePath P p (additiveScales m P t) y) (chartGauge (w t) y) x i j) u d)
          (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,M,hr,hρ,_,gamma⟩ := multi_gamma_box hm ha hb hd le
  obtain ⟨B,der⟩ := multi_gradient_box lo ha hb hd le C
  refine ⟨min r 1,ρ,fun n => B n + 4*(2 * frechetSmulCost M B n),lt_min hr one_pos,hρ,?_⟩
  intro P p w u sm valid hit hw bound y i j
  have sc : SmallScale P r := ⟨sm.1.trans_le (min_le_left _ _),
    sm.2.1.trans_le (min_le_left _ _),sm.2.2.trans_le (min_le_left _ _)⟩
  have gauge := der (sm.1.le.trans (min_le_right _ _)) valid hw bound y
  have g := gamma sc valid u hit y
  let U := closedBall (p y).center (δ/2)
  let z := (P.a / radiusAt P.a y)^(ν+1)
  have hz : 0 ≤ z :=
    Real.rpow_nonneg (div_nonneg P.ha.le (P.ha.le.trans (radius_lower P.ha y))) _
  let A (l : I) (t : Tip → ℝ) (x : E) :=
    christoffel (tipwisePath P p (additiveScales m P t) y) x l i j
  let b (l : I) (t : Tip → ℝ) (x : E) := chartGauge (w t) y x l
  let L (x : E) (t : Tip → ℝ) := partialDeriv (fun a => chartGauge (w t) y a j) i x
  let F (l : I) (x : E) (t : Tip → ℝ) := A l t x * b l t x
  have sf (l : I) (x : E) (h : x ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) (F l x) u :=
    ((g l i j).1 x h).mul ((gauge i l).1 x h).1
  have ss (x : E) (h : x ∈ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun t => ∑ l, F l x t) u :=
    ContDiffAt.sum fun l _ => sf l x h
  have sl (x : E) (h : x ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) (L x) u := ((gauge i j).1 x h).2
  refine ⟨fun x h => (sl x h).sub (ss x h),?_⟩
  intro n d unit
  have h (l : I) : Box U (δ/2) α (fun x => iteratedFDeriv ℝ n (F l x) u d)
      (2 * frechetSmulCost M B n * z) :=
    multi_box_product (f:=A l) (g:=b l) (half_pos hd) hz (g l i j).1
      (fun x hx => ((gauge i l).1 x hx).1) (g l i j).2
      (fun k v hv => ((gauge i l).2 k v hv).1) n d unit
  rw [add_mul,mul_assoc 4]
  apply (((gauge i j).2 n d unit).2.sub (Box.sum h (half_pos hd).le) (half_pos hd).le).of_eqOn
  intro x hx
  change iteratedFDeriv ℝ n (L x) u d - (∑ l, iteratedFDeriv ℝ n (F l x) u d) =
    iteratedFDeriv ℝ n (L x - fun t => ∑ l, F l x t) u d
  rw [iteratedFDeriv_sub_apply ((sl x hx).of_le (by simp)) ((ss x hx).of_le (by simp)),
    iteratedFDeriv_fun_sum_apply (f:=fun l => F l x) (fun l _ => (sf l x hx).of_le (by simp)),
    sub_apply, sum_apply]

end Ricci5.Kummer.RealGeometry
