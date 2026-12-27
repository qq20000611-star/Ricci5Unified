import Ricci5.KummerAdditiveDecay
import Ricci5.KummerTipErrorJets
import Ricci5.KummerMetricJetProduct
import Ricci5.KummerMetricJetOscillation
import Ricci5.KummerTipDirection
import Ricci5.KummerAdditiveCharts
import Ricci5.KummerPeriodRateBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter derivatives of the actual normalized metric. The
constant spatial part of the metric cannot be dropped before
differentiating the common volume factor. It vanishes in the
two-point difference, and its positive jets decay by the mass law. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


def additiveChartEntry (m : ℝ) (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (y : Resolved) (i j : I) (x : E) (u : Tip → ℝ) : ℝ :=
  additiveCharts m P p u y x i j

set_option maxHeartbeats 4000000 in
theorem additive_chart_decay {m δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ (r ρ : ℝ) (C : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < C n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ y i j, ∀ x ∈ ball (p y).center δ,
        ContDiffAt ℝ (⊤ : ℕ∞) (additiveChartEntry m P p y i j x) u ∧
        ∀ n, (0 < n → ‖iteratedFDeriv ℝ n (additiveChartEntry m P p y i j x) u‖ ≤
          C n * (P.a / radiusAt P.a y)^4) ∧
        ∀ z ∈ ball (p y).center δ,
          ‖iteratedFDeriv ℝ n (additiveChartEntry m P p y i j x) u -
            iteratedFDeriv ℝ n (additiveChartEntry m P p y i j z) u‖ ≤
          C n * ((P.a / radiusAt P.a y)^4 * dist x z) := by
  obtain ⟨r,ρ,D,G,_,hr,hρ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨s,σ,H,hs,hσ,hH,dec⟩ := additive_factor_decay hm
  obtain ⟨t,τ,_,_,ht,hτ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨a,L,ha,_,est⟩ := tip_error_jets hd le D
  obtain ⟨R,_,upper⟩ := radius_upper
  let K := max R 1
  have hk : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  let B (n : ℕ) := H n * K^4
  let Q := frechetSmulCost G L
  refine ⟨min (min r s) (min a (min t 1)),min ρ (min σ τ),fun n => B n + (|Q n|+1),
    lt_min (lt_min hr hs) (lt_min ha (lt_min ht one_pos)),lt_min hρ (lt_min hσ hτ),
    fun n => add_pos (mul_pos (hH n) (pow_pos hk _)) (by positivity),?_⟩
  intro P p small valid u hu y i j x hx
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
  have hp := P.ha.trans_le (radius_lower P.ha y)
  let ε := (P.a / radiusAt P.a y)^4
  have he : 0 ≤ ε := by unfold ε; positivity
  have pc (n) (hn : 0 < n) : ‖iteratedFDeriv ℝ n (additiveFactor m P) u‖ ≤ B n * ε := by
    unfold B ε
    rw [mul_assoc, ← mul_pow]
    refine (decay n hn).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ P.ha.le ?_ 4) (hH n).le)
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm K]
    exact mul_le_mul_of_nonneg_left up P.ha.le
  let φ (v) := additiveScales m P v (tipAt y)
  obtain ⟨dφ,_,coeff⟩ := tip_direction_bounds (h:=0) d.1 d.2 (by simp) (tipAt y)
  have jet' := est (red ((min_le_right _ _).trans (min_le_left _ _))) valid φ u
    (hit (tipAt y)) dφ (fun n => (coeff n).1) y i j
  let F (z : E) (v) := areaEntryError P (p y) i j (φ v,z)
  have eq (z) : additiveChartEntry m P p y i j z =
      fun v => additiveFactor m P v * ((1:Square) i j + F z v) := by
    funext v
    dsimp only [F,areaEntryError]
    rw [add_sub_cancel]
    rfl
  have unit : |(1:Square) i j| ≤ 1 := by
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  obtain ⟨df,bf⟩ := jet' x hx
  rw [eq x]
  refine ⟨g.1.mul (contDiffAt_const.add df),?_⟩
  intro n
  have q : Q n ≤ |Q n|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  constructor
  · intro hn
    exact (metric_jet_product g.1 df he unit g.2 pc (fun k => (bf k).1) n hn).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right q _) he)
  · intro z hz
    rw [eq z]
    have nn := mul_nonneg he (dist_nonneg (x:=x) (y:=z))
    have pos : 0 < B n := mul_pos (hH n) (pow_pos hk _)
    exact (metric_jet_oscillation (b:=(1:Square) i j) g.1 df (jet' z hz).1 nn g.2
      (fun k => (bf k).2 z hz) n).trans
      (mul_le_mul_of_nonneg_right (q.trans (le_add_of_nonneg_left pos.le)) nn)

end Ricci5.Kummer.RealGeometry
