import Ricci5.KummerHigherSpatialGain
import Ricci5.KummerSpatialRescale
import Ricci5.KummerAreaHigherSource
import Ricci5.KummerTipwiseDescent

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All spatial orders for the area forcing with a common scale threshold. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2700000 in
theorem area_higher_solution {ν α δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (B T : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ s C : ℝ, 0 < s ∧ s < δ/2 ∧ 0 < C ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ y, ∀ b ∈ ball (1:ℝ) (1/2), ∀ c : ℝ, |c| ≤ T →
      ∀ u : E → E, OnBall u (p y).center (δ/2) α (B * P.a^(ν+1)) →
      (∀ x ∈ ball (p y).center δ,
        roughOne (areaPath P p b y) u x = c • bianchiRows P p ν b y x) →
      ContDiffOn ℝ (k+2 : ℕ) u (ball (p y).center s) ∧
      Control (closedBall (p y).center s) α k (fullJet u) (C * P.a^(ν+1)) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  obtain ⟨r,hr,src⟩ := area_higher_source lo hi hd le ha hb
  refine ⟨min ε (min r capScaleThreshold),lt_min he (lt_min hr capScaleThreshold_pos),?_⟩
  intro k
  obtain ⟨D,_,bound⟩ := src k []
  obtain ⟨s,C,hs,lt,hc,gain⟩ := (box hd le).higher_spatial_gain hd (by linarith) ha hb B (T*D) k
  refine ⟨s,C,hs,lt,hc,?_⟩
  intro P p sm valid y b hit c size u init eq
  have red {a : ℝ} (l : min ε (min r capScaleThreshold) ≤ a) : SmallScale P a :=
    ⟨sm.1.trans_le l,sm.2.1.trans_le l,sm.2.2.trans_le l⟩
  have cap := red ((min_le_right _ _).trans (min_le_right _ _))
  have g := gain (areaLabel P (p y)) (areaLabel_mem (red (min_le_left _ _)) (valid y)) b
    (ball_subset_closedBall hit) _ (Real.rpow_pos_of_pos P.ha (ν+1)) u
  rw [areaLabel_center] at g
  refine g init ?_
  intro j
  rw [mul_assoc T D]
  have src' := bound (red ((min_le_right _ _).trans (min_le_left _ _))) (valid y) b hit j
  apply (src'.scale size).congr
  intro x hx
  have near := isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)
  filter_upwards [near] with z hz
  have germ : areaProfile (b,areaLabel P (p y)) =ᶠ[𝓝 z] areaPath P p b y := by
    filter_upwards [isOpen_ball.mem_nhds hz] with a ha'
    exact areaPath_eq cap valid le (ball_subset_closedBall hit) y ha'
  rw [rough_metric_germ germ u,eq z hz]
  rfl

end Ricci5.Kummer.RealGeometry
