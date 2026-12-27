import Ricci5.KummerMixedCylinder
import Ricci5.KummerRawRaise

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth operator on the compact cylinder takes a full covector
jet to the raised vector. Derivatives are controlled in the scaled chart. -/
noncomputable section
open Filter Topology Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Spatial
open private areaAct areaAct_smooth from Ricci5.KummerAreaRaiseBound
set_option synthInstance.maxSize 8192
local instance mrr1 : NormedAddCommGroup FullJet := inferInstance
local instance mrr2 : NormedSpace ℝ FullJet := inferInstance
local instance mrr3 : NormedAddCommGroup (FullJet →L[ℝ] E) := inferInstance
local instance mrr4 : NormedSpace ℝ (FullJet →L[ℝ] E) := inferInstance
local notation "∞" => (⊤ : ℕ∞)

def raiseRow (P : BackgroundScale) (p : Resolved → SchauderPatch) (y : Resolved)
    (x : E) (b : ℝ) : FullJet →L[ℝ] E :=
  (rawRaise P p y x b).comp (ContinuousLinearMap.fst ℝ E _)

set_option maxHeartbeats 2700000 in
theorem mixed_raise_row {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ ∀ k n : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 < M ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ y,
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c : X → ℝ},
        c u ∈ ball (1:ℝ) (1/2) → ContDiffAt ℝ ∞ c u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) →
        Mixed (closedBall (p y).center (δ/2)) α k u n (fun x v => raiseRow P p y x (c v)) M := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  let A : (ℝ × AreaLabel) × E → FullJet →L[ℝ] E :=
    fun z => (areaAct z).comp (ContinuousLinearMap.fst ℝ E _)
  have sm (z) (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
      ContDiffAt ℝ ∞ A z := (areaAct_smooth h hz).clm_comp contDiffAt_const
  refine ⟨min ε capScaleThreshold,lt_min he capScaleThreshold_pos,?_⟩
  intro k n B bn
  obtain ⟨M,mp,get⟩ := mixed_cylinder h.compact h.centers sm hd (by linarith) ha hb bn k n
  refine ⟨M,mp,?_⟩
  intro P p small valid y X _ _ u c hit hc bc
  have red {a : ℝ} (e : min ε capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le e,small.2.1.trans_le e,small.2.2.trans_le e⟩
  have mem := areaLabel_mem (red (min_le_left _ _)) (valid y)
  have est := get _ mem (ball_subset_closedBall hit) hc bc
  rw [areaLabel_center] at est
  apply est.congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
  filter_upwards [hc.continuousAt.eventually (isOpen_ball.mem_nhds hit)] with v hv
  have eq := areaPath_eq (red (min_le_right _ _)) valid le (ball_subset_closedBall hv) y hz
  unfold raiseRow rawRaise A areaAct
  rw [← eq]
  <;> rfl

end Ricci5.Kummer.RealGeometry
