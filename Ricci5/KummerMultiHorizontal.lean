import Ricci5.KummerMultiCovariant
import Ricci5.KummerAdditiveRateBox
import Ricci5.KummerAdditiveResidual

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mixed directional estimates for the true horizontal variation,
including the connection derivative, the variation of the covector
and the derivative of the overall normalization. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight
open scoped ContDiff


set_option maxHeartbeats 3900000 in
theorem additive_horizontal_box {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
        {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:Tip → ℝ) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1)) →
      ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) →
      ∀ y (i j : I), Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => iteratedFDeriv ℝ n (fun v => additiveHorizontal m v h (w v) y x i j) u d)
        (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,B,hr,hρ,grad⟩ := multi_covariant_box hm lo ha hb hd le C
  obtain ⟨s,σ,M,hs,hσ,hM,rate⟩ := additive_rate_box hm hd le ha hb
  obtain ⟨t,τ,_,ht,hτ,_,smooth⟩ := additive_chart_decay hm hd le
  obtain ⟨q,η,_,_,hq,hη,_,_,inputs⟩ := additive_inputs hm one_pos
  let D := fun n => |M n + (B n + B n)| + 1
  refine ⟨min (min r s) (min t (min q capScaleThreshold)),min (min ρ σ) (min τ η),D,
    lt_min (lt_min hr hs) (lt_min ht (lt_min hq capScaleThreshold_pos)),lt_min (lt_min hρ hσ)
    (lt_min hτ hη),fun n => by unfold D; positivity,?_⟩
  intro P p w u sm valid hit hw bw h hh n d unit y i j
  have red {a : ℝ} (e : min (min r s) (min t (min q capScaleThreshold)) ≤ a) : SmallScale P a :=
    ⟨sm.1.trans_le e,sm.2.1.trans_le e,sm.2.2.trans_le e⟩
  have sub {a : ℝ} (e : min (min ρ σ) (min τ η) ≤ a) := ball_subset_ball e hit
  have aux : min (min r s) (min t (min q capScaleThreshold)) ≤ min q capScaleThreshold :=
    (min_le_right _ _).trans (min_le_right _ _)
  have sc := red (aux.trans (min_le_right _ _))
  have inputs' := inputs P (red (aux.trans (min_le_left _ _)))
  have g := grad (red ((min_le_left _ _).trans (min_le_left _ _))) valid
    (sub ((min_le_left _ _).trans (min_le_left _ _))) hw bw y
  have b := rate (red ((min_le_left _ _).trans (min_le_right _ _))) valid u
    (sub ((min_le_left _ _).trans (min_le_right _ _))) h hh n d unit y i j
  have cf := smooth (red ((min_le_right _ _).trans (min_le_left _ _))) valid u
    (sub ((min_le_right _ _).trans (min_le_left _ _))) y i j
  have low := radius_lower P.ha y
  have hp := P.ha.trans_le low
  have pow : (P.a / radiusAt P.a y)^4 ≤ (P.a / radiusAt P.a y)^(ν+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos P.ha hp) ((div_le_one hp).mpr low)
      (by norm_num; linarith)
  have e := (half_pos hd).le
  have bound := (b.mono (mul_le_mul_of_nonneg_left pow (hM n).le)).sub
    (((g i j).2 n d unit).add ((g j i).2 n d unit) e) e
  rw [← add_mul,← add_mul] at bound
  have major : M n + (B n + B n) ≤ D n :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply (bound.mono (mul_le_mul_of_nonneg_right major
    (Real.rpow_nonneg (div_nonneg P.ha.le hp.le) _))).of_eqOn
  intro x hx
  have hitx := closedBall_subset_ball (half_lt_self hd) hx
  let f (v) := tipMetricRate P p (additiveFactor m P) (additiveScales m P) v h y x i j
  let a (l k : I) (v) := gradOne (tipwisePath P p (additiveScales m P v) y)
    (chartGauge (w v) y) x l k
  have eq : (fun v => additiveHorizontal m v h (w v) y x i j) =ᶠ[𝓝 u]
      f - (a i j + a j i) := by
    filter_upwards [isOpen_ball.mem_nhds (sub ((min_le_right _ _).trans (min_le_right _ _)))]
      with v hv
    exact additive_horizontal_components hm sc valid le (inputs' v hv).2.2.1 h (w v) y x hitx i j
  have df : ContDiffAt ℝ n f u :=
    ((cf x hitx).1.fderiv_right (by simp)).clm_apply
      contDiffAt_const
  have da (l k : I) : ContDiffAt ℝ n (a l k) u := ((g l k).1 x hx).of_le (by simp)
  have key : iteratedFDeriv ℝ n (f - (a i j + a j i)) u =
      iteratedFDeriv ℝ n f u -
        (iteratedFDeriv ℝ n (a i j) u + iteratedFDeriv ℝ n (a j i) u) := by
    exact (iteratedFDeriv_sub_apply df ((da i j).add (da j i))).trans
      (congrArg (fun v => iteratedFDeriv ℝ n f u - v) (iteratedFDeriv_add_apply (da i j) (da j i)))
  exact congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Tip → ℝ) ℝ => L d)
    (((eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds).trans key).symm

end Ricci5.Kummer.RealGeometry
