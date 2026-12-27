import Ricci5.KummerTipOperatorSmooth
import Ricci5.KummerTipwiseIso
import Ricci5.KummerFrechetInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint, all-orders derivative estimates for the operator and its
inverse on the cube of sixteen independent relative length scales. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 3200000 in
theorem tipwise_smooth_isomorphism {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ η : ℝ) (M N : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < η ∧ η ≤ 1/2 ∧ (∀ n, 0 < M n ∧ 0 < N n) ∧
      ∀ P : BackgroundScale, SmallScale P r →
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∃ (A : (Tip → ℝ) → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : (Tip → ℝ) → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (1:Tip → ℝ) η) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (1:Tip → ℝ) η) ∧
        ∀ b ∈ ball (1:Tip → ℝ) η,
          (∀ f u, MetricEquation (tipwisePath P p b) u f ↔ A b u = f) ∧
          (∀ f u, A b u = f ↔ u = T b f) ∧
          ∀ n, ‖iteratedFDeriv ℝ n A b‖ ≤ M n ∧ ‖iteratedFDeriv ℝ n T b‖ ≤ N n := by
  obtain ⟨r,δ,B,η,_,_,hr,hd,le,_,he,_,_,get⟩ := tipwise_isomorphism lo hi ha hb
  obtain ⟨s,M,hs,hM,op⟩ := tipwise_operator_smooth lo ha hb hd le
  let N := iteratedSolveCost (2*B) M (fun _ => 1)
  refine ⟨min r s,δ,min η (1/2),M,fun n => |N n|+1,lt_min hr hs,hd,le,lt_min he (by norm_num),
    min_le_right _ _,fun n => ⟨hM n,by positivity⟩,?_⟩
  intro P small
  have red {a : ℝ} (h : min r s ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,iso⟩ := get P (red (min_le_left _ _))
  obtain ⟨A,sa,act⟩ := op (red (min_le_right _ _)) L.valid_patch
  let _ := WeightedC2.complete P L.patch ν δ ha
  let U := ball (1:Tip → ℝ) (min η (1/2))
  have sub : U ⊆ ball (1:Tip → ℝ) (1/2) := ball_subset_ball (min_le_right _ _)
  have smooth (b) (h : b ∈ U) := sa.contDiffAt (isOpen_ball.mem_nhds (sub h))
  have inv (b) (h : b ∈ U) : (A b).IsInvertible ∧ ‖(A b).inverse‖ ≤ 2*B := by
    obtain ⟨T,norm,_,_,eq⟩ := iso b
      (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) h))
    have pair (f u) := ((act b (sub h)).1 f u).symm.trans (eq f u)
    have e : A b = T.symm.toContinuousLinearMap := ContinuousLinearMap.ext fun x =>
      (pair (T.symm x) x).mpr (T.apply_symm_apply x).symm
    have unit : (A b).IsInvertible := ⟨T.symm,e.symm⟩
    have rep : (A b).inverse = T.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro f
      exact (pair f _).mp (unit.self_apply_inverse _)
    exact ⟨unit, rep.symm ▸ norm⟩
  refine ⟨L.patch,L.valid_patch,A,fun b => (A b).inverse,sa.mono sub,?_,?_⟩
  · exact fun b h => (InverseVariation.inverse_smooth (inv b h).1 (smooth b h)).contDiffWithinAt
  intro b h
  obtain ⟨unit,bound⟩ := inv b h
  obtain ⟨eq,est⟩ := act b (sub h)
  refine ⟨eq,?_,fun n => ⟨est n,?_⟩⟩
  · intro f u
    rw [eq_comm (a := u), unit.inverse_apply_eq, eq_comm]
  · exact (frechet_inverse_bound unit (smooth b h) bound est n).trans
      ((le_abs_self (N n)).trans (le_add_of_nonneg_right zero_le_one))

end Ricci5.Kummer.RealGeometry
