import Ricci5.KummerAreaSpatialSource
import Ricci5.KummerSpatialAxes

import Ricci5.KummerMixedRows
import Ricci5.KummerPeriodMetricBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All mixed derivatives of the area metric relative to the identity.
Subtracting the identity retains fourth-power decay at order zero. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial GaugeWeight

set_option maxHeartbeats 2400000 in
theorem area_higher_error {α δ : ℝ}
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∀ l : List (Option I), ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ i j,
        Control (closedBall A.center (δ/2)) α k
          (fun x => 1 * mixD l (areaEntryError P A i j) (b,x))
          (D * (P.a/radiusAt P.a y)^4) := by
  obtain ⟨r,hr,get⟩ := area_error_decay hd le
  let ε := min r capScaleThreshold
  have red {P : BackgroundScale} (sm : SmallScale P ε) {a : ℝ} (e : ε ≤ a) :
      SmallScale P a := ⟨sm.1.trans_le e,sm.2.1.trans_le e,sm.2.2.trans_le e⟩
  have base (l : List (Option I)) : ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P ε → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ i j,
        Osc (closedBall A.center (δ/2)) α
          (fun x => 1 * mixD l (areaEntryError P A i j) (b,x))
          (D * (P.a/radiusAt P.a y)^4) := by
    obtain ⟨D,pos,bound⟩ := get l
    refine ⟨D+D/(δ/2)^α,by positivity,?_⟩
    intro P A y sm valid b hit i j
    simp only [one_mul]
    have g := bound.holder pos hd le ha hb (red sm (min_le_left _ _)) valid hit (i,j)
    have nn := g.nonneg
    rw [show (D+D/(δ/2)^α)*(P.a/radiusAt P.a y)^4 =
      D*(P.a/radiusAt P.a y)^4 + D*(P.a/radiusAt P.a y)^4/(δ/2)^α by ring]
    have pn : 0 ≤ D*(P.a/radiusAt P.a y)^4/(δ/2)^α := by positivity
    refine ⟨add_nonneg nn pn,fun x hx => (g.sup x hx).trans (le_add_of_nonneg_right pn),?_⟩
    intro x hx z hz
    rw [dist_eq_norm]
    exact (g.holder (half_pos hd) x hx z hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left nn) (by positivity))
  refine ⟨ε,lt_min hr capScaleThreshold_pos,?_⟩
  intro k
  induction k with
  | zero => simpa only [Control] using base
  | succ n ih =>
    intro l
    obtain ⟨A,ap,val⟩ := base l
    choose D pos step using fun i : I => ih (some i :: l)
    obtain ⟨M,upper⟩ := (Set.finite_range D).bddAbove
    have up (i : I) : D i ≤ M := upper (Set.mem_range_self i)
    refine ⟨max A (4*M),ap.trans_le (le_max_left _ _),?_⟩
    intro P U y sm valid b hit i j
    have nn : 0 ≤ (P.a/radiusAt P.a y)^4 := by positivity
    rw [max_mul_of_nonneg _ _ nn,mul_assoc]
    refine mixed_control_step l ?_ (val sm valid b hit i j) ?_
    · intro x hx
      exact area_error_smoothAt (red sm (min_le_right _ _)) valid le hit
        (closedBall_subset_ball (half_lt_self hd) hx) i j
    · intro a
      exact (step a sm valid b hit i j).mono (Subset.refl _) (mul_le_mul_of_nonneg_right (up a) nn)

set_option maxHeartbeats 2100000 in
theorem area_mixed_error {α δ : ℝ}
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ k n : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P r → A.valid P y δ →
        ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c : X → ℝ},
        c u ∈ ball (1:ℝ) (1/2) → ContDiffAt ℝ (⊤ : ℕ∞) c u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) → ∀ i j,
        Mixed (closedBall A.center (δ/2)) α k u n
          (fun x v => areaEntryError P A i j (c v,x)) (D * (P.a/radiusAt P.a y)^4) := by
  obtain ⟨r,hr,src⟩ := area_higher_error hd le ha hb
  refine ⟨min r capScaleThreshold,lt_min hr capScaleThreshold_pos,?_⟩
  intro k n B bn
  choose D pos get using fun i : ℕ => src k (List.replicate i none)
  obtain ⟨M,mp,up⟩ := finite_order_majorant D n
  refine ⟨compCost B n*M,mul_pos (compCost_pos bn n) mp,?_⟩
  intro P A y sm valid X _ _ u c hit hc bd i j
  have red {e : ℝ} (h : min r capScaleThreshold ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le h,sm.2.1.trans_le h,sm.2.2.trans_le h⟩
  have cap := red (min_le_right _ _)
  rw [mul_assoc]
  apply mixed_comp (F:=fun x b => areaEntryError P A i j (b,x)) hc bd
  · intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
    have h := area_error_smoothAt cap valid le hit hz i j
    exact h.comp (c u) (contDiffAt_id.prodMk contDiffAt_const)
  intro a ha'
  have val := get a (red (min_le_left _ _)) valid _ hit i j
  apply (val.mono (Subset.refl _) (mul_le_mul_of_nonneg_right (up a ha')
    (by positivity : 0 ≤ (P.a/radiusAt P.a y)^4))).congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
  rw [one_mul]
  exact mixD_parameter isOpen_ball (fun _ ht => area_error_smoothAt cap valid le ht hz i j) a _ hit

end Ricci5.Kummer.RealGeometry
