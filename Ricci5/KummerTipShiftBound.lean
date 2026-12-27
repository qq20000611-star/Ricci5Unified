import Ricci5.KummerMixedRaiseBound
import Ricci5.KummerRawRaise
import Ricci5.KummerLocalGaugeJet
import Ricci5.KummerPeriodShiftBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted, mixed inverse-metric estimate for a selected tip.
The map to its scale may depend on all sixteen parameters. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 3000000 in
theorem tip_shift_bound {ν α δ : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (D C : ℕ → ℝ) :
    ∃ (r : ℝ) (B : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < B n) ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch} {φ : (Tip → ℝ) → ℝ}
      {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → φ u ∈ ball (1:ℝ) (1/2) →
      ContDiffAt ℝ (⊤ : ℕ∞) φ u → (∀ n, ‖iteratedFDeriv ℝ n φ u‖ ≤ D n) →
      ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1)) →
      ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) → ∀ y s, 0 < s → s < δ →
        OnBall (fun x => iteratedFDeriv ℝ n
          (fun v => rawRaise P p y x (φ v) (chartGauge (w v) y x)) u d)
          (p y).center s α (B n * (P.a/radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,M,hr,_,get⟩ := raw_raise_bound ha hb hd le
  obtain ⟨K,_,read⟩ := chartGauge_bound lo hd
  let B := fun n => mixedRaiseCost D M K n 0 C
  refine ⟨min r 1,fun n => |B n|+1,lt_min hr one_pos,fun n => by positivity,?_⟩
  intro P p φ w u sm valid hit hp bp hw bw n d unit y s hs sub
  have sc : SmallScale P r :=
    ⟨sm.1.trans_le (min_le_left _ _),sm.2.1.trans_le (min_le_left _ _),
      sm.2.2.trans_le (min_le_left _ _)⟩
  have reg (x) (hx : x ∈ ball (p y).center δ) :
      ∀ᶠ v in 𝓝 u, ContDiffAt ℝ (⊤ : ℕ∞) (rawRaise P p y x) (φ v) := by
    filter_upwards [hp.continuousAt.eventually (isOpen_ball.mem_nhds hit)] with v hv
    exact (get sc valid _ hv y).1 x hx
  have aux := mixed_raise_bound (A:=rawRaise P p y)
    (R:=fun t : WeightedC2 P p ν α δ => chartGauge t y)
    (K:=K) (M:=M) (z:=(P.a / radiusAt P.a y)^(ν+1)) (α:=α) (o:=(p y).center)
    sub (Real.rpow_nonneg P.ha.le (ν+1))
    (fun x hx => ⟨chartGaugeCLM P (p:=p) ν α y hx, fun _ => rfl⟩)
    (fun t b => read (sm.1.le.trans (min_le_right _ _)) valid t b y s sub)
    reg (fun k _ _ q => (get sc valid _ hit y).2 k hs sub q)
    hp bp n 0 hw bw d unit
  simp only [iteratedDeriv_zero] at aux
  have hz := Real.rpow_nonneg (div_nonneg P.ha.le (P.ha.trans_le (radius_lower P.ha y)).le) (ν+1)
  exact aux.mono (Subset.refl _) (mul_le_mul_of_nonneg_right
    ((le_abs_self (B n)).trans (le_add_of_nonneg_right zero_le_one)) hz)

end Ricci5.Kummer.RealGeometry
