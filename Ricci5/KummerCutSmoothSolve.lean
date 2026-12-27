import Ricci5.KummerAreaOperatorSmooth
import Ricci5.KummerAreaForcingSmooth
import Ricci5.KummerAreaGauge
import Ricci5.KummerSmoothSolution
import Ricci5.KummerIteratedInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform all-order parameter estimates for the actual truncated
radial family. The weighted spaces and charts do not move with b.
The parameter interval is fixed before the background and works for
all derivative orders at once. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option maxHeartbeats 3200000 in
theorem cut_area_smooth_solve {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ η : ℝ) (M N C : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < η ∧ η ≤ 1/2 ∧
      (∀ n, 0 < M n ∧ 0 < N n ∧ 0 < C n) ∧
      ∀ P : BackgroundScale, SmallScale P r →
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∃ (A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
        (w : ℝ → WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (1:ℝ) η) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (1:ℝ) η) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) w (ball (1:ℝ) η) ∧
        ∀ b ∈ ball (1:ℝ) η,
          (∀ f u, MetricEquation (areaPath P p b) u f ↔ A b u = f) ∧
          (∀ f u, A b u = f ↔ u = T b f) ∧
          (∀ u, RadialGaugeEquation b u ↔ u = w b) ∧
          ∀ n, ‖iteratedDeriv n A b‖ ≤ M n ∧ ‖iteratedDeriv n T b‖ ≤ N n ∧
            ‖iteratedDeriv n w b‖ ≤ C n * P.a^(ν+1) := by
  obtain ⟨r,δ,B,η,_,_,hr,hd,le,_,he,_,_,iso⟩ := area_isomorphism lo hi ha hb
  obtain ⟨s,M,hs,hM,op⟩ := area_operator_smooth lo ha hb hd le
  obtain ⟨t,D,ht,hD,source⟩ := area_forcing_smooth lo hi hd le ha hb
  let N := iteratedSolveCost (2*B) M (fun _ => 1)
  let C := iteratedSolveCost (2*B) M D
  refine ⟨min r (min s t),δ,min η (1/2),M,fun n => |N n|+1,fun n => |C n|+1,
    lt_min hr (lt_min hs ht),hd,le,lt_min he (by norm_num),min_le_right _ _,
    fun n => ⟨hM n,by positivity,by positivity⟩,?_⟩
  intro P small
  have red {a : ℝ} (h : min r (min s t) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,inv⟩ := iso P (red (min_le_left _ _))
  obtain ⟨A,sa,act,bound⟩ := op (red ((min_le_right _ _).trans (min_le_left _ _))) L.valid_patch
  obtain ⟨f,sf,rows⟩ := source (red ((min_le_right _ _).trans (min_le_right _ _))) L.valid_patch
  let U := ball (1:ℝ) (min η (1/2))
  have openU : IsOpen U := isOpen_ball
  have sub : U ⊆ ball (1:ℝ) (1/2) := ball_subset_ball (min_le_right _ _)
  have hA := sa.mono sub
  have hF := sf.mono sub
  have point (b : ℝ) (hit : b ∈ U) :
      ∃ S : TestSource P ν α ≃L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖S.toContinuousLinearMap‖ ≤ 2*B ∧ ∀ g u, A b u = g ↔ u = S g := by
    obtain ⟨S,norm,_,_,spec⟩ := inv b
      (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hit))
    exact ⟨S,norm,fun g u => (act b (sub hit) g u).symm.trans (spec g u)⟩
  let _ := WeightedC2.complete P L.patch ν δ ha
  obtain ⟨T,hT,law,est⟩ := smooth_solution_operator openU hA point
  have eq (b : ℝ) (hit : b ∈ U) (g) : A b (T b g) = g := (law b hit g _).mpr rfl
  have hW := smooth_operator_apply hT hF
  have m := fun n b (hit : b ∈ U) => (bound n b (sub hit)).1
  have d := fun n b (hit : b ∈ U) => (rows n b (sub hit)).1
  refine ⟨L.patch,L.valid_patch,A,T,fun b => T b (f b),hA,hT,hW,?_⟩
  intro b hit
  refine ⟨act b (sub hit),law b hit,?_,?_⟩
  · intro u
    have read := (rows 0 b (sub hit)).2
    rw [iteratedDeriv_zero] at read
    rw [← law b hit,← act b (sub hit)]
    constructor
    · intro e y x hx
      exact (e y x hx).trans (read y x hx).symm
    · intro e y x hx
      exact (e y x hx).trans (read y x hx)
  · intro n
    have n1 : N n ≤ |N n|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    have c1 : C n ≤ |C n|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    exact ⟨m n b hit,(iterated_inverse_bound openU hA hT eq m est n b hit).trans n1,
      (iterated_solve_bound openU hA hW hF (fun z hz => eq z hz (f z)) m d est n b hit).trans
        (mul_le_mul_of_nonneg_right c1 (Real.rpow_nonneg P.ha.le _))⟩

end Ricci5.Kummer.RealGeometry
