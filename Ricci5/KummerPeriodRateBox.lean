import Ricci5.KummerPeriodMetricBox
import Ricci5.KummerBoxProductDecay
import Ricci5.KummerNormalizedGauge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform Hölder estimates for the full rate of the homothetic period
family. Every positive derivative of the scalar factor carries a fourth
power of the exceptional scale. The fixed surface has bounded radius,
so these terms obey the same fourth-power decay as the metric jets. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem period_factor_box {S : Set E} {s α u K : ℝ} {P : BackgroundScale} {y : Resolved}
    {c : ℝ → ℝ} {H : ℕ → ℝ} (hK : 1 ≤ K) (up : radiusAt P.a y ≤ K)
    (pos : ∀ n, 0 < H n)
    (jets : ∀ n, ‖iteratedDeriv n c u‖ ≤ H n ∧
      (n ≠ 0 → ‖iteratedDeriv n c u‖ ≤ H n * P.a^4)) (n : ℕ) :
    Box S s α (fun _ => iteratedDeriv n c u)
      (H n * K^4 * (if n = 0 then 1 else (P.a / radiusAt P.a y)^4)) := by
  have hp := P.ha.trans_le (radius_lower P.ha y)
  have bound : ‖iteratedDeriv n c u‖ ≤
      H n * K^4 * (if n = 0 then 1 else (P.a / radiusAt P.a y)^4) := by
    split_ifs with hn
    · rw [mul_one]
      exact (jets n).1.trans (le_mul_of_one_le_right (pos n).le (one_le_pow₀ hK))
    · rw [mul_assoc, ← mul_pow]
      refine ((jets n).2 hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ P.ha.le ?_ 4) (pos n).le)
      rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm K]
      exact mul_le_mul_of_nonneg_left up P.ha.le
  have nonneg := (norm_nonneg _).trans bound
  refine ⟨nonneg,fun _ _ => by rw [← Real.norm_eq_abs]; exact bound,?_⟩
  intro x _ z _
  rw [sub_self,abs_zero,mul_zero]
  exact mul_nonneg nonneg (Real.rpow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 1200000 in
theorem period_rate_box {α ν δ : ℝ} (hi : ν < 2) (ha : 0 < α)
    (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (H : ℕ → ℝ) (pos : ∀ n, 0 < H n) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ u ∈ ball (0:ℝ) ρ, ∀ c : ℝ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) c u →
      (∀ n, ‖iteratedDeriv n c u‖ ≤ H n ∧ (n ≠ 0 → ‖iteratedDeriv n c u‖ ≤ H n * P.a^4)) →
      ∀ y i j, (∀ x ∈ closedBall (p y).center (δ/2), ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => normPeriodRate P (p y) c t x i j) u) ∧
      ∀ n, Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => iteratedDeriv n (fun t => normPeriodRate P (p y) c t x i j) u)
        (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,C,hr,hρ,hC,box⟩ := period_metric_box ha hb hd le
  obtain ⟨R,_,upper⟩ := radius_upper
  obtain ⟨τ,_,hτ,_,maps,sm,_⟩ := area_parameter (by norm_num : (0:ℝ) < 1/2)
  let K := max R 1
  have hk : 1 ≤ K := le_max_right _ _
  let M := fun n => H n * K^4
  refine ⟨min r (min capScaleThreshold 1),min ρ τ,
    fun n => 2 * scalarProductCost M C (n+1),
    lt_min hr (lt_min capScaleThreshold_pos one_pos),lt_min hρ hτ,?_⟩
  intro P p small valid u hu c hc jets y i j
  have red {a : ℝ} (h : min r (min capScaleThreshold 1) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have scale := red ((min_le_right _ _).trans (min_le_left _ _))
  have smallA := (red ((min_le_right _ _).trans (min_le_right _ _))).1.le
  have up : radiusAt P.a y ≤ K := (upper P.ha smallA y).trans (le_max_left _ _)
  have hit := ball_subset_ball (min_le_right ρ τ) hu
  have near := closedBall_subset_ball (x:=(p y).center) (half_lt_self hd)
  let g := fun (t : ℝ) (x : E) => areaPath P p (areaCoordinate t) y x i j
  have smooth (x : E) (hx : x ∈ closedBall (p y).center (δ/2)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun t => g t x) u := by
    have err := area_error_smoothAt scale (valid y) le (maps hit) (near hx) i j
    have entry : ContDiffAt ℝ (⊤ : ℕ∞) (areaEntry P (p y) i j) (areaCoordinate u,x) := by
      simpa only [areaEntryError, Pi.add_def, sub_add_cancel] using
        err.add (contDiffAt_const (c:=(1:Square) i j))
    exact entry.comp u ((sm.contDiffAt (isOpen_ball.mem_nhds hit)).prodMk contDiffAt_const)
  constructor
  · intro x hx
    have h := hc.mul (smooth x hx)
    exact (h.fderiv_right (m:=((⊤:ℕ∞):WithTop ℕ∞)) (by simp)).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))
  intro n
  have lo := radius_lower P.ha y
  have hp := P.ha.trans_le lo
  have ratio := (div_le_one hp).mpr lo
  have pow : (P.a / radiusAt P.a y)^4 ≤ (P.a / radiusAt P.a y)^(ν+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos P.ha hp) ratio (by norm_num; linarith)
  have bound := box_product_decay (f:=fun t _ => c t) (g:=g) (M:=M) (C:=C)
    (ε:=(P.a / radiusAt P.a y)^4) (α:=α) (half_pos hd).le (by positivity)
    (pow_le_one₀ (div_nonneg P.ha.le hp.le) ratio) (fun _ _ => hc) smooth
    (period_factor_box hk up pos jets)
    (fun k => box (red (min_le_left _ _)) valid u (ball_subset_ball (min_le_left _ _) hu) k y i j)
    (n+1) (Nat.succ_ne_zero _)
  have cost := scalarProductCost_nonneg (D:=M) (C:=C)
    (fun k => mul_nonneg (pos k).le (by positivity)) (fun k => (hC k).le) (n+1)
  simp only [iteratedDeriv_succ'] at bound
  exact bound.mono (mul_le_mul_of_nonneg_left pow (by positivity))

end Ricci5.Kummer.RealGeometry
