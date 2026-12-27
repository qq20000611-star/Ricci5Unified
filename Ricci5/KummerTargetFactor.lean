import Ricci5.KummerTargetProfile
import Ricci5.KummerPrescribedVolume
import Ricci5.KummerPeriodFactor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All positive-order additive period derivatives of the actual
volume-normalizing factor are fourth order in the core scale.
The prescribed positive volume is fixed before choosing the constants. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

set_option maxHeartbeats 2000000 in
theorem target_factor_bounds {m : ℝ} (hm : 0 < m) :
    ∃ (r ρ : ℝ) (C : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < C n) ∧
      MapsTo areaCoordinate (ball (0:ℝ) ρ) (ball (1:ℝ) (1/2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) areaCoordinate (ball (0:ℝ) ρ) ∧
      ∀ P : BackgroundScale, SmallScale P r →
        ContDiffOn ℝ (⊤ : ℕ∞) (targetRoot m P) (ball (0:ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (targetFactor m P) (ball (0:ℝ) ρ) ∧
        ∀ n, ∀ u ∈ ball (0:ℝ) ρ,
          ‖iteratedDeriv n (targetRoot m P) u‖ ≤ C n ∧
          ‖iteratedDeriv n (targetFactor m P) u‖ ≤ C n ∧
          (n ≠ 0 → ‖iteratedDeriv n (targetRoot m P) u‖ ≤ C n * P.a^4 ∧
            ‖iteratedDeriv n (targetFactor m P) u‖ ≤ C n * P.a^4) := by
  obtain ⟨c,k,hc,_,he⟩ := targetRoot_profile hm
  obtain ⟨r,D,hr,_,h⟩ := target_profile c k hc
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
  have e : EqOn (targetRoot m P) (targetVolRoot c k (P.a^4) ∘ areaCoordinate) (ball (0:ℝ) ρ) :=
    fun _ hu => he P cap _ (ball_subset_closedBall (ball_subset_ball le hu))
  have g : EqOn (targetFactor m P) ((fun b => (targetVolRoot c k (P.a^4) b)⁻¹) ∘ areaCoordinate)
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
