import Ricci5.KummerAreaForcing
import Ricci5.KummerBianchiJets
import Ricci5.KummerSmoothAssembly

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth dependence of the global Bianchi source on the actual
radial deformation. All parameter orders use the same scale threshold
and the same reference test-source norm. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option maxHeartbeats 2000000 in
theorem area_forcing_smooth {ν α δ : ℝ} (lo : 0 < ν) (hi : ν < 2) (hd : 0 < δ)
    (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < C n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∃ f : ℝ → TestSource P ν α, ContDiffOn ℝ (⊤ : ℕ∞) f (ball (1:ℝ) (1/2)) ∧
        ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n f b‖ ≤ C n * P.a^(ν+1) ∧
          ∀ y, ∀ x ∈ ball (p y).center δ,
            (p y).read P (ν+2) (TestSource.toForm (iteratedDeriv n f b)) x =
              bianchiJetRows P p ν n b y x := by
  obtain ⟨r,hr,est⟩ := area_bianchi_source lo hi hd le ha hb
  choose D hD loc using fun n : ℕ => est (List.replicate n none)
  obtain ⟨s,K,hs,hK,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) (half_lt_self hd).le
  obtain ⟨t,_,_,ht,_,_,bounds⟩ := area_metric_bounds ha hb hd le
  refine ⟨min (min r s) (min t capScaleThreshold),fun n => K*D n,
    lt_min (lt_min hr hs) (lt_min ht capScaleThreshold_pos),fun n => mul_pos hK (hD n),?_⟩
  intro P p small valid
  have red {a : ℝ} (h : min (min r s) (min t capScaleThreshold) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have near := (bounds (red ((min_le_right _ _).trans (min_le_left _ _))) valid).1
  have base : ∀ b ∈ ball (1:ℝ) (1/2), FrameLaw P p (ν+2) δ (bianchiJetRows P p ν 0 b) := by
    intro b hit
    have read := bianchi_assembled sc valid hd le hit
      (fun c hc => (near c (ball_subset_closedBall hc) (dist c 1) le_rfl).regular) ν
    rw [bianchiJetRows_zero]
    intro y x hx z T eq
    rw [← read y x hx,← read z _ (mem_ball_self hd),eq]
  have patch : PatchComparison P p ν α (δ/2) K := comp (red ((min_le_left _ _).trans (min_le_right _ _))) valid
  obtain ⟨f,smooth,spec⟩ := smooth_assembly (F:=bianchiJetRows P p ν) (B:=fun n => D n*P.a^(ν+1))
    valid hd patch base (bianchiJetRows_deriv sc valid le ν)
    (fun n => mul_nonneg (hD n).le (Real.rpow_nonneg P.ha.le _))
    (fun n b hit y => loc n (red ((min_le_left _ _).trans (min_le_left _ _))) (valid y) b hit)
  refine ⟨f,smooth,?_⟩
  intro n b hit
  rw [mul_assoc K]
  exact spec n b hit

end Ricci5.Kummer.RealGeometry
