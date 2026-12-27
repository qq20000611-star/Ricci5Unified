import Ricci5.KummerCovariantBox
import Ricci5.KummerPeriodRateBox
import Ricci5.KummerPrescribedLie

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Spatial Hölder bounds for every parameter derivative of the
horizontal variation, including the derivative of the volume factor. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 3300000 in
theorem period_horizontal_box {ν α δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4)
    (C H : ℕ → ℝ) (pos : ∀ n, 0 < H n) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : ℝ → WeightedC2 P p ν α δ} {c : ℝ → ℝ} {u : ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:ℝ) ρ →
      (∀ᶠ t in 𝓝 u, areaCoordinate t ∈ ball (1:ℝ) (1/2) ∧ 0 < c t) →
      ContDiffAt ℝ (⊤ : ℕ∞) w u → ContDiffAt ℝ (⊤ : ℕ∞) c u →
      (∀ n, ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1)) →
      (∀ n, ‖iteratedDeriv n c u‖ ≤ H n ∧ (n ≠ 0 → ‖iteratedDeriv n c u‖ ≤ H n * P.a^4)) →
      ∀ n y (i j : I),
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedDeriv n (fun t => normalizedHorizontal c t (w t) y x i j) u)
          (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,B,hr,hρ,grad⟩ := period_covariant_box lo ha hb hd le C
  obtain ⟨s,η,M,hs,hη,rate⟩ := period_rate_box hi ha hb hd le H pos
  let D := fun n => |M n + (B n + B n)| + 1
  refine ⟨min capScaleThreshold (min r s),min ρ η,D,
    lt_min capScaleThreshold_pos (lt_min hr hs),lt_min hρ hη,fun n => by unfold D; positivity,?_⟩
  intro P p w c u sm valid hit near hw hc bw bc n y i j
  have red {a : ℝ} (h : min capScaleThreshold (min r s) ≤ a) : SmallScale P a :=
    ⟨sm.1.trans_le h,sm.2.1.trans_le h,sm.2.2.trans_le h⟩
  have sr := red ((min_le_right _ _).trans (min_le_left _ _))
  have ss := red ((min_le_right _ _).trans (min_le_right _ _))
  have g := grad sr valid (ball_subset_ball (min_le_left _ _) hit) hw bw y
  have b := rate ss valid u (ball_subset_ball (min_le_right _ _) hit) c hc bc y i j
  have hp := (half_pos hd).le
  have h := (b.2 n).sub (((g i j).2 n).add ((g j i).2 n) hp) hp
  rw [← add_mul,← add_mul] at h
  have he : 0 ≤ (P.a / radiusAt P.a y)^(ν+1) :=
    Real.rpow_nonneg (div_nonneg P.ha.le (P.ha.trans_le (radius_lower P.ha y)).le) _
  have major : M n + (B n + B n) ≤ D n :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply (h.mono (mul_le_mul_of_nonneg_right major he)).of_eqOn
  intro x hx
  let f (t : ℝ) := normPeriodRate P (p y) c t x i j
  let a (l k : I) (t : ℝ) :=
    gradOne (areaPath P p (areaCoordinate t) y) (chartGauge (w t) y) x l k
  have eq : (fun t => normalizedHorizontal c t (w t) y x i j) =ᶠ[𝓝 u]
      f - (a i j + a j i) := by
    filter_upwards [near] with t ht
    exact normalized_horizontal_components (red (min_le_left _ _)) valid le ht.1 ht.2
      (w t) y x (closedBall_subset_ball (half_lt_self hd) hx) i j
  have df : ContDiffAt ℝ n f u := (b.1 x hx).of_le (by simp)
  have da (l k : I) : ContDiffAt ℝ n (a l k) u := ((g l k).1 x hx).of_le (by simp)
  refine Eq.trans ?_ (eq.iteratedDeriv_eq n).symm
  change iteratedDeriv n f u - (iteratedDeriv n (a i j) u + iteratedDeriv n (a j i) u) = _
  rw [iteratedDeriv_sub (g:=a i j + a j i) df ((da i j).add (da j i)),
    iteratedDeriv_add (da i j) (da j i)]

end Ricci5.Kummer.RealGeometry
