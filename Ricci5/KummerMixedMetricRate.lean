import Ricci5.KummerAreaMixedError
import Ricci5.KummerMixedRateProduct
import Ricci5.KummerAdditiveRateBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Spatial Hölder bounds for every parameter derivative of the
volume-normalized metric rate. The constant part of the unnormalized
metric contributes the positive derivatives of the mass factor. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice GaugeWeight

set_option maxHeartbeats 4000000 in
theorem mixed_metric_rate {m δ α : ℝ} (hm : 0 < m) (hd : 0 < δ)
    (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ k n : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∀ y i j,
      Mixed (closedBall (p y).center (δ/2)) α k u n (fun x v =>
        tipMetricRate P p (additiveFactor m P) (additiveScales m P) v h y x i j)
        (M * (P.a / radiusAt P.a y)^4) := by
  obtain ⟨r,ρ,D,G,_,hr,hρ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨s,σ,H,hs,hσ,hH,dec⟩ := additive_factor_decay hm
  obtain ⟨t,τ,_,_,ht,hτ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨a,ap,est⟩ := area_mixed_error hd le ha hb
  obtain ⟨R,_,upper⟩ := radius_upper
  let K := max R 1
  have kp : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min (min r s) (min a (min t 1)),min ρ (min σ τ),
    lt_min (lt_min hr hs) (lt_min ap (lt_min ht one_pos)),lt_min hρ (lt_min hσ hτ),?_⟩
  intro k n
  obtain ⟨D',dp,du⟩ := finite_order_majorant D (n+1)
  obtain ⟨G',gp,gu⟩ := finite_order_majorant G (n+1)
  obtain ⟨H',hp,hu'⟩ := finite_order_majorant H (n+1)
  obtain ⟨J,jp,error⟩ := est k (n+1) D' dp.le
  refine ⟨2^n*(H'*K^4)+2^(n+1)*(G'*J),by positivity,?_⟩
  intro P p small valid u hu h hh y i j
  have red {e : ℝ} (he : min (min r s) (min a (min t 1)) ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le he,small.2.1.trans_le he,small.2.2.trans_le he⟩
  have tr : min (min r s) (min a (min t 1)) ≤ min t 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have sub {e : ℝ} (he : min ρ (min σ τ) ≤ e) := ball_subset_ball he hu
  obtain ⟨d,g,_⟩ := jet P (red ((min_le_left _ _).trans (min_le_left _ _))) u
    (sub (min_le_left _ _))
  have decay := dec P (red ((min_le_left _ _).trans (min_le_right _ _))) u
    (sub ((min_le_right _ _).trans (min_le_left _ _)))
  have hit := (inputs P (red (tr.trans (min_le_left _ _))) u
    (sub ((min_le_right _ _).trans (min_le_right _ _)))).2.2.1
  have up : radiusAt P.a y ≤ K :=
    (upper P.ha (red (tr.trans (min_le_right _ _))).1.le y).trans (le_max_left _ _)
  have hr' := P.ha.trans_le (radius_lower P.ha y)
  have pc (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ (l+1) (additiveFactor m P) u‖ ≤
        H'*K^4 * (P.a/radiusAt P.a y)^4 := by
    rw [mul_assoc,← mul_pow]
    refine (decay _ (Nat.succ_pos l)).1.trans (mul_le_mul (hu' _ (by omega))
      (pow_le_pow_left₀ P.ha.le ?_ 4) (by positivity) hp.le)
    rw [← mul_div_assoc,le_div_iff₀ hr',mul_comm K]
    exact mul_le_mul_of_nonneg_left up P.ha.le
  let φ (v) := additiveScales m P v (tipAt y)
  obtain ⟨dφ,_,coeff⟩ := tip_direction_bounds (h:=0) d.1 d.2 (by simp) (tipAt y)
  have ef := error (c:=φ) (u:=u) (red ((min_le_right _ _).trans (min_le_left _ _)))
    (valid y) (hit (tipAt y)) dφ (fun l hl => (coeff l).1.trans (du l hl)) i j
  have unit : ‖(1:Square) i j‖ ≤ 1 := by
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  have result := mixed_rate_product ef g.1 (G := G') (fun l hl => (g.2 l).trans (gu l hl)) pc hh unit
  simp only [areaEntryError,add_sub_cancel] at result
  exact result

end Ricci5.Kummer.RealGeometry
