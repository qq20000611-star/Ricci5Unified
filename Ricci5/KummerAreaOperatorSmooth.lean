import Ricci5.KummerSmoothOperatorAssembly
import Ricci5.KummerAreaTrial

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Actual smooth rough Laplacian in the fixed weighted spaces.
For each order the upper bound precedes the choice of the background.
The zeroth order action is identified on the whole open chart. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000 in
theorem area_operator_smooth {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < M n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∃ A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α,
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (1:ℝ) (1/2)) ∧
        (∀ b ∈ ball (1:ℝ) (1/2), ∀ f u, MetricEquation (areaPath P p b) u f ↔ A b u = f) ∧
        ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n A b‖ ≤ M n ∧
          ∀ u y, ∀ x ∈ ball (p y).center δ,
            (p y).read P (ν+2) (TestSource.toForm (iteratedDeriv n A b u)) x =
              areaTrial n b u y x := by
  obtain ⟨r,D,hr,hD,coeff⟩ := area_coeff_jets ha hb hd le
  obtain ⟨s,K,hs,hK,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) (half_lt_self hd).le
  obtain ⟨t,_,ht,_,image⟩ := area_image lo ha hb hd le
  refine ⟨min (min r s) (min t capScaleThreshold),fun n => K*(4*D n),
    lt_min (lt_min hr hs) (lt_min ht capScaleThreshold_pos),
    fun n => mul_pos hK (mul_pos (by norm_num) (hD n)),?_⟩
  intro P p small valid
  have red {a : ℝ} (h : min (min r s) (min t capScaleThreshold) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have patch : PatchComparison P p ν α (δ/2) K :=
    comp (red ((min_le_left _ _).trans (min_le_right _ _))) valid
  have jet := coeff (red ((min_le_left _ _).trans (min_le_left _ _))) valid
  have base (u : WeightedC2 P p ν α δ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2)) :
      FrameLaw P p (ν+2) δ (areaTrial 0 b u) := by
    obtain ⟨f,eq,_⟩ := image (red ((min_le_right _ _).trans (min_le_left _ _))) valid
      b (ball_subset_closedBall hit) u
    intro y x hx z T e
    rw [areaTrial_zero sc valid le hit u y x hx,
      areaTrial_zero sc valid le hit u z _ (mem_ball_self hd),eq y x hx,eq z _ (mem_ball_self hd),e]
  obtain ⟨A,smooth,rows⟩ := smooth_operator_assembly (F:=areaTrial) (M:=fun n => 4*D n)
    valid hd patch hK.le base
    (fun u n b hit y x hx j => areaTrial_deriv n u y x j ((jet n b hit y j).1 x hx))
    (fun n => mul_nonneg (by norm_num) (hD n).le)
    (fun u n b hit y j => areaTrial_box (hD n).le ha hb hd le n u y j (jet n b hit y j).2)
    (fun n b y x hx j => jet_action_linear (areaCoeffJet P p n b) y x hx j)
  refine ⟨A,smooth,?_,rows⟩
  intro b hit f u
  have read (y) (x) (hx : x ∈ ball (p y).center δ) :
      (p y).read P (ν+2) (TestSource.toForm (A b u)) x =
        roughOne (areaPath P p b y) ((p y).read P ν (WeightedC2.toForm u)) x := by
    have e := (rows 0 b hit).2 u y x hx
    rw [iteratedDeriv_zero] at e
    exact e.trans (areaTrial_zero sc valid le hit u y x hx)
  constructor
  · intro eq
    apply TestSource.toForm_injective P ν α
    apply patch_read_ext (ν:=ν+2) valid hd
    intro y
    exact (read y _ (mem_ball_self hd)).trans (eq y _ (mem_ball_self hd))
  · rintro rfl y x hx
    exact (read y x hx).symm

end Ricci5.Kummer.RealGeometry
