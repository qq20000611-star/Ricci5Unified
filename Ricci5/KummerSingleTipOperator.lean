import Ricci5.KummerAreaOperatorSmooth
import Ricci5.KummerTipwiseDescent
import Ricci5.KummerTipwiseImage

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Varying one exceptional scale while holding all other scales fixed.
The zeroth row is the full rough Laplacian on every patch. The higher
rows vanish on patches whose selected tip differs from the moving tip. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice
open GaugeWeight

def singleTipScale (t : Tip) (c : ℝ) : Tip → ℝ := fun j => if j = t then c else 1

theorem singleTipScale_mem (t : Tip) {c : ℝ} (h : c ∈ ball (1:ℝ) (1/2)) (j : Tip) :
    singleTipScale t c j ∈ ball (1:ℝ) (1/2) := by
  unfold singleTipScale
  split
  · exact h
  · exact mem_ball_self (by norm_num)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000 in
theorem single_tip_operator {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < M n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ t : Tip,
      ∃ A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α,
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (1:ℝ) (1/2)) ∧
        (∀ b ∈ ball (1:ℝ) (1/2), ∀ f u,
          MetricEquation (tipwisePath P p (singleTipScale t b)) u f ↔ A b u = f) ∧
        ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n A b‖ ≤ M n := by
  obtain ⟨r,D,hr,hD,coeff⟩ := area_coeff_jets ha hb hd le
  obtain ⟨s,K,hs,hK,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) (half_lt_self hd).le
  refine ⟨min (min r s) capScaleThreshold,fun n => K*(4*D n),
    lt_min (lt_min hr hs) capScaleThreshold_pos,
    fun n => mul_pos hK (mul_pos (by norm_num) (hD n)),?_⟩
  intro P p small valid t
  have red {a : ℝ} (h : min (min r s) capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have sc := red (min_le_right _ _)
  have patch : PatchComparison P p ν α (δ/2) K :=
    comp (red ((min_le_left _ _).trans (min_le_right _ _))) valid
  have jet := coeff (red ((min_le_left _ _).trans (min_le_left _ _))) valid
  let F : ℕ → ℝ → WeightedC2 P p ν α δ → PatchRows := fun n b u y =>
    if tipAt y = t ∨ n = 0 then areaTrial n (singleTipScale t b (tipAt y)) u y else 0
  have zero (u : WeightedC2 P p ν α δ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2))
      (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
      F 0 b u y x = roughOne (tipwisePath P p (singleTipScale t b) y)
        ((p y).read P ν (WeightedC2.toForm u)) x := by
    simp only [F, or_true, ite_true]
    exact areaTrial_zero sc valid le (singleTipScale_mem t hit _) u y x hx
  have base (u : WeightedC2 P p ν α δ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2)) :
      FrameLaw P p (ν+2) δ (F 0 b u) := by
    have law : DriftCompatible P p ν α δ (tipwisePath P p (singleTipScale t b)) :=
      tipwise_compatible sc valid hd le
        (fun j => ball_subset_closedBall (singleTipScale_mem t hit j))
        (fun j => areaPath_regular_at sc valid le (singleTipScale_mem t hit j))
    intro y x hx z T e
    rw [zero u b hit y x hx, zero u b hit z _ (mem_ball_self hd)]
    exact rough_frame_of_drift valid hd law u y x hx z T e
  have der (u : WeightedC2 P p ν α δ) (n : ℕ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2))
      (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) (j : I) :
      HasDerivAt (fun c => F n c u y x j) (F (n+1) b u y x j) b := by
    by_cases eq : tipAt y = t
    · simp only [F, singleTipScale, eq, true_or, ite_true]
      exact areaTrial_deriv n u y x j ((jet n b hit y j).1 x hx)
    · simp only [F, singleTipScale, eq, false_or, ite_false, Nat.add_one_ne_zero,
        Pi.zero_apply]
      exact hasDerivAt_const _ _
  have bound (u : WeightedC2 P p ν α δ) (n : ℕ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2))
      (y : Resolved) (j : I) : Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => F n b u y x j) (4*D n*‖u‖) := by
    by_cases eq : tipAt y = t ∨ n = 0
    · simp only [F, ite_eq_left eq]
      exact areaTrial_box (hD n).le ha hb hd le n u y j
        (jet n _ (singleTipScale_mem t hit (tipAt y)) y j).2
    · have nn : 0 ≤ 4*D n*‖u‖ := mul_nonneg (mul_nonneg (by norm_num) (hD n).le) (norm_nonneg _)
      simp only [F, ite_eq_right eq, Pi.zero_apply]
      refine ⟨nn,fun _ _ => by simpa only [abs_zero] using nn,?_⟩
      intro x _ z _
      rw [sub_self,abs_zero,mul_zero]
      exact mul_nonneg nn (Real.rpow_nonneg (norm_nonneg _) _)
  have lin (n : ℕ) (b : ℝ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) (j : I) :
      ∃ L : WeightedC2 P p ν α δ →ₗ[ℝ] ℝ, ∀ u, L u = F n b u y x j := by
    by_cases eq : tipAt y = t ∨ n = 0
    · simp only [F, ite_eq_left eq]
      exact jet_action_linear (areaCoeffJet P p n (singleTipScale t b (tipAt y))) y x hx j
    · simp only [F, ite_eq_right eq, Pi.zero_apply]
      exact ⟨0,fun _ => rfl⟩
  obtain ⟨A,smooth,rows⟩ := smooth_operator_assembly (F:=F) (M:=fun n => 4*D n)
    valid hd patch hK.le base der (fun n => mul_nonneg (by norm_num) (hD n).le) bound lin
  refine ⟨A,smooth,?_,fun n b hit => (rows n b hit).1⟩
  intro b hit f u
  have read (y) (x) (hx : x ∈ ball (p y).center δ) :
      (p y).read P (ν+2) (TestSource.toForm (A b u)) x =
        roughOne (tipwisePath P p (singleTipScale t b) y)
          ((p y).read P ν (WeightedC2.toForm u)) x := by
    have e := (rows 0 b hit).2 u y x hx
    rw [iteratedDeriv_zero] at e
    exact e.trans (zero u b hit y x hx)
  constructor
  · intro eq
    apply TestSource.toForm_injective P ν α
    apply patch_read_ext (ν:=ν+2) valid hd
    intro y
    exact (read y _ (mem_ball_self hd)).trans (eq y _ (mem_ball_self hd))
  · rintro rfl y x hx
    exact (read y x hx).symm

end Ricci5.Kummer.RealGeometry
