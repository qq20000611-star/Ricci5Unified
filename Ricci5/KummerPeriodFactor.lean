import Ricci5.KummerVolumeProfile
import Ricci5.KummerPeriodVolume
import Ricci5.KummerSmallComposition
import Ricci5.KummerPeriodTransfer

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The explicit relative density has total mass 1 - 8π²a⁴b⁴.
Control the square root and its reciprocal on one additive period
interval. Every positive-order derivative retains the fourth power. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

def periodFactor (P : BackgroundScale) (u : ℝ) : ℝ := (periodRoot P u)⁻¹

theorem periodFactor_pos (P : BackgroundScale) (u : ℝ) :
    0 < periodFactor P u := inv_pos.mpr (periodRoot_pos P u)

set_option maxHeartbeats 2000000 in
theorem period_factor_bounds :
    ∃ (r ρ : ℝ) (C : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < C n) ∧
      MapsTo areaCoordinate (ball (0:ℝ) ρ) (ball (1:ℝ) (1/2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) areaCoordinate (ball (0:ℝ) ρ) ∧
      ∀ P : BackgroundScale, SmallScale P r →
        ContDiffOn ℝ (⊤ : ℕ∞) (periodRoot P) (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (periodFactor P) (ball (0:ℝ) ρ) ∧
        ∀ n, ∀ u ∈ ball (0:ℝ) ρ,
          ‖iteratedDeriv n (periodRoot P) u‖ ≤ C n ∧
          ‖iteratedDeriv n (periodFactor P) u‖ ≤ C n ∧
          (n ≠ 0 → ‖iteratedDeriv n (periodRoot P) u‖ ≤ C n * P.a^4 ∧
            ‖iteratedDeriv n (periodFactor P) u‖ ≤ C n * P.a^4) := by
  obtain ⟨r,D,hr,_,h⟩ := volume_profile
  obtain ⟨ρ,K,hρ,le,maps,sm,_,bound,_⟩ := area_parameter (by norm_num : (0:ℝ) < 1/2)
  refine ⟨min capScaleThreshold (min r 1),ρ,compositeCost D K,
    lt_min capScaleThreshold_pos (lt_min hr one_pos),hρ,compositeCost_pos D K,maps,sm,?_⟩
  intro P small
  have cap : SmallScale P capScaleThreshold :=
    ⟨small.1.trans_le (min_le_left _ _),small.2.1.trans_le (min_le_left _ _),
      small.2.2.trans_le (min_le_left _ _)⟩
  have p := small.1.le.trans (min_le_right _ _)
  have pa : P.a^4 ≤ r :=
    (pow_le_of_le_one P.ha.le (p.trans (min_le_right _ _)) (by norm_num : (4:ℕ) ≠ 0)).trans
      (p.trans (min_le_left _ _))
  have nn := pow_nonneg P.ha.le 4
  obtain ⟨root,fac,est⟩ := h (P.a^4) ⟨nn,pa⟩
  have e : EqOn (periodRoot P) (volRoot (P.a^4) ∘ areaCoordinate) (ball (0:ℝ) ρ) :=
    fun _ hu => periodRoot_formula cap (ball_subset_closedBall (ball_subset_ball le hu))
  have g : EqOn (periodFactor P) ((fun b => (volRoot (P.a^4) b)⁻¹) ∘ areaCoordinate)
      (ball (0:ℝ) ρ) := fun _ hu => congrArg Inv.inv (e hu)
  obtain ⟨sr,br⟩ := period_comp_bound (C:=D) maps sm bound root (fun n b hb => (est n b hb).1)
  obtain ⟨sf,bf⟩ := period_comp_bound (C:=D) maps sm bound fac (fun n b hb => (est n b hb).2.1)
  refine ⟨sr.congr e,sf.congr g,?_⟩
  intro n u hu
  rw [e.iteratedDeriv_of_isOpen isOpen_ball n hu,g.iteratedDeriv_of_isOpen isOpen_ball n hu]
  refine ⟨br n u hu,bf n u hu,fun hn => ⟨?_,?_⟩⟩
  · exact composite_positive_order isOpen_ball isOpen_ball sm root maps nn
      (fun k b hk hb => ((est k b hb).2.2 hk).1) bound n u hn hu
  · exact composite_positive_order isOpen_ball isOpen_ball sm fac maps nn
      (fun k b hk hb => ((est k b hb).2.2 hk).2) bound n u hn hu

end Ricci5.Kummer.RealGeometry
