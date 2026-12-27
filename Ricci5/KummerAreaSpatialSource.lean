import Ricci5.KummerAreaSource
import Ricci5.KummerBianchiJets
import Ricci5.KummerMixedSpatialSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Actual weighted Bianchi forcing, with one additional spatial
derivative in operator norm. The threshold is common to every mixed
word, and the constant is independent of the patch and background. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial

set_option maxHeartbeats 1800000 in
theorem area_spatial_source {α ν δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ j,
        DerivativeBound (fun x => A.scale P ^ (ν+1) * mixD l (areaBianchi P A j) (b,x))
          A.center (δ/2) α (D * P.a^(ν+1)) := by
  obtain ⟨r,hr,get⟩ := area_bianchi_source lo hi hd le ha hb
  refine ⟨min r capScaleThreshold,lt_min hr capScaleThreshold_pos,?_⟩
  intro l
  choose D pos box using fun i : I => get (some i :: l)
  obtain ⟨M,upper⟩ := (Set.finite_range D).bddAbove
  have up (i : I) : D i ≤ M := upper (Set.mem_range_self i)
  have hm := (pos 0).trans_le (up 0)
  refine ⟨4 * (M + M / (δ/2)^α),by positivity,?_⟩
  intro P A y sm valid b hit j
  have red {a : ℝ} (e : min r capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨sm.1.trans_le e,sm.2.1.trans_le e,sm.2.2.trans_le e⟩
  have nn := Real.rpow_nonneg P.ha.le (ν+1)
  rw [show 4 * (M + M / (δ/2)^α) * P.a^(ν+1) =
    4 * (M * P.a^(ν+1) + M * P.a^(ν+1) / (δ/2)^α) by ring]
  refine mixed_spatial_source l (half_pos hd) (mul_nonneg hm.le nn) ?_ ?_
  · intro x hx
    exact area_bianchi_joint_smooth (red (min_le_right _ _)) valid le hit
      (closedBall_subset_ball (half_lt_self hd) hx) j
  · intro i
    exact (box i (red (min_le_left _ _)) valid b hit j).mono
      (mul_le_mul_of_nonneg_right (up i) nn)

end Ricci5.Kummer.RealGeometry
