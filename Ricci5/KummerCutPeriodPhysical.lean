import Ricci5.KummerPeriodPhysical
import Ricci5.KummerCutPeriodSolve

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform physical estimates for the actual derivatives in the
additive marked period parameter, down to every small cap scale. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option maxHeartbeats 2000000 in
theorem cut_period_physical {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (C D : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧
      (∀ n, 0 < C n ∧ 0 < D n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∃ w : ℝ → WeightedC2 P p ν α δ, ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:ℝ) ρ) ∧
        ∀ u ∈ ball (0:ℝ) ρ,
          (∀ tip side, capAreaPeriod P tip side (areaCoordinate u) =
            capAreaPeriod P tip side 1 + P.a^2*u) ∧
          (∀ v, PeriodGaugeEquation u v ↔ v = w u) ∧
          ∀ n, ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1) ∧
            ∀ y s, s < δ →
              OnBall (fun x => iteratedDeriv n
                (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u)
                (p y).center s α (D n * P.a^(ν+1) / (radiusAt P.a y)^ν) := by
  obtain ⟨r,δ,ρ,_,_,C,hr,hd,le,hρ,_,pos,solve⟩ := cut_period_smooth_solve lo hi ha hb
  obtain ⟨K,hk,est⟩ := iterated_physical_bound lo hd
  refine ⟨min r 1,δ,ρ,C,fun n => K*C n,lt_min hr one_pos,hd,le,hρ,
    fun n => ⟨(pos n).2.2,mul_pos hk (pos n).2.2⟩,?_⟩
  intro R hit
  obtain ⟨P,a,S,p,valid,_,_,w,_,_,smooth,spec⟩ := solve R ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have small : P.a ≤ 1 := by
    rw [a]
    exact pow_le_one₀ hit.1.le (hit.2.le.trans (min_le_right _ _))
  refine ⟨P,a,S,p,valid,w,smooth,?_⟩
  intro u hu
  obtain ⟨period,_,_,eq,bound⟩ := spec u hu
  exact ⟨period,eq,fun n => ⟨(bound n).2.2,
    est small valid isOpen_ball smooth n hu (bound n).2.2⟩⟩

end Ricci5.Kummer.RealGeometry
