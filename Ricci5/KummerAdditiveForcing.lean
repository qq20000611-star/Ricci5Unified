import Ricci5.KummerTipSmoothForcing
import Ricci5.KummerAdditiveData
import Ricci5.KummerAdditiveCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global weighted sources for every unit direction in the sixteen
independent additive area coordinates, with total volume held fixed. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


def AdditiveGaugeEquation {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ : ℝ} (m : ℝ) (u h : Tip → ℝ) (w : WeightedC2 P p ν α δ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    roughOne (additiveCharts m P p u y) ((p y).read P ν (WeightedC2.toForm w)) x =
      TipBianchiRow P p ν (additiveFactor m P) (additiveScales m P) u h y x

set_option maxHeartbeats 2400000 in
theorem additive_forcing {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ (r ρ : ℝ) (C : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < C n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∃ f : (Tip → ℝ) → TestSource P ν α,
        ∀ u ∈ ball (0:Tip → ℝ) ρ,
          ContDiffAt ℝ (⊤ : ℕ∞) f u ∧
          (∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ C n * P.a^(ν+1)) ∧
          (∀ y, ∀ x ∈ ball (p y).center δ,
            (p y).read P (ν+2) (TestSource.toForm (f u)) x =
              TipBianchiRow P p ν (additiveFactor m P) (additiveScales m P) u h y x) ∧
          ∀ w : WeightedC2 P p ν α δ,
            AdditiveGaugeEquation m u h w ↔ MetricEquation (additiveCharts m P p u) w (f u) := by
  obtain ⟨r,ρ,D,_,_,hr,hρ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨s,σ,_,_,hs,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨t,C,ht,hC,source⟩ := tip_smooth_forcing lo hi hd le ha hb D
  refine ⟨min t (min r s),min ρ σ,C,lt_min ht (lt_min hr hs),lt_min hρ hσ,hC,?_⟩
  intro P p small valid h hh
  have red {e : ℝ} (he : min t (min r s) ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le he,small.2.1.trans_le he,small.2.2.trans_le he⟩
  obtain ⟨f,spec⟩ := source (red (min_le_left _ _)) valid (additiveFactor m P)
    (additiveScales m P) h hh
  refine ⟨f,?_⟩
  intro u hu
  obtain ⟨d,g,_⟩ := jet P (red ((min_le_right _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left _ _) hu)
  have hits := (inputs P (red ((min_le_right _ _).trans (min_le_right _ _))) u
    (ball_subset_ball (min_le_right _ _) hu)).2.2.1
  obtain ⟨smooth,est,read⟩ := spec u hits (additiveFactor_pos hm P u)
    (g.1.differentiableAt (by simp)) d.1 d.2
  refine ⟨smooth,est,read,?_⟩
  intro w
  constructor
  · exact fun eq y x hx => (eq y x hx).trans (read y x hx).symm
  · exact fun eq y x hx => (eq y x hx).trans (read y x hx)

end Ricci5.Kummer.RealGeometry
