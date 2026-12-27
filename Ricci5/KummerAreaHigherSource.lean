import Ricci5.KummerAreaSpatialSource
import Ricci5.KummerSpatialAxes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The small-scale threshold is chosen once for all orders. The
constants depend on the derivative word and the order, but not on
the patch or the physical scale. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial

set_option maxHeartbeats 2400000 in
theorem area_higher_source {α ν δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∀ l : List (Option I), ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ j,
        Control (closedBall A.center (δ/2)) α k
          (fun x => A.scale P ^ (ν+1) * mixD l (areaBianchi P A j) (b,x))
          (D * P.a^(ν+1)) := by
  obtain ⟨r,hr,get⟩ := area_bianchi_source lo hi hd le ha hb
  let ε := min r capScaleThreshold
  have red {P : BackgroundScale} (sm : SmallScale P ε) {a : ℝ} (e : ε ≤ a) :
      SmallScale P a := ⟨sm.1.trans_le e,sm.2.1.trans_le e,sm.2.2.trans_le e⟩
  have base (l : List (Option I)) : ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P ε → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ j,
        Osc (closedBall A.center (δ/2)) α
          (fun x => A.scale P ^ (ν+1) * mixD l (areaBianchi P A j) (b,x))
          (D * P.a^(ν+1)) := by
    obtain ⟨D,pos,bound⟩ := get l
    refine ⟨D+D/(δ/2)^α,by positivity,?_⟩
    intro P A y sm valid b hit j
    have g := bound (red sm (min_le_left _ _)) valid b hit j
    have nn := g.nonneg
    rw [show (D+D/(δ/2)^α)*P.a^(ν+1) =
      D*P.a^(ν+1) + D*P.a^(ν+1)/(δ/2)^α by ring]
    have pn : 0 ≤ D*P.a^(ν+1)/(δ/2)^α := by positivity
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
    intro P U y sm valid b hit j
    have nn := Real.rpow_nonneg P.ha.le (ν+1)
    rw [max_mul_of_nonneg _ _ nn,mul_assoc]
    refine mixed_control_step l ?_ (val sm valid b hit j) ?_
    · intro x hx
      exact area_bianchi_joint_smooth (red sm (min_le_right _ _)) valid le hit
        (closedBall_subset_ball (half_lt_self hd) hx) j
    · intro i
      exact (step i sm valid b hit j).mono (Subset.refl _) (mul_le_mul_of_nonneg_right (up i) nn)

end Ricci5.Kummer.RealGeometry
