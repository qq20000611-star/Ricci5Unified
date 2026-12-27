import Ricci5.KummerTipSourceFrame
import Ricci5.KummerAreaForcing
import Ricci5.KummerSmoothAssembly

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth global Bianchi source for the variation of a single tip.
Restricting to a fixed tip commutes with parameter differentiation.
Its chart estimates have the same scale factor as the full source. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder GaugeWeight

set_option maxHeartbeats 2000000 in
theorem tip_source_smooth {ν α δ : ℝ} (lo : 0 < ν) (hi : ν < 2) (hd : 0 < δ)
    (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < C n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ t : Tip,
      ∃ f : ℝ → TestSource P ν α, ContDiffOn ℝ (⊤ : ℕ∞) f (ball (1:ℝ) (1/2)) ∧
        ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n f b‖ ≤ C n * P.a^(ν+1) ∧
          ∀ y, ∀ x ∈ ball (p y).center δ,
            (p y).read P (ν+2) (TestSource.toForm (iteratedDeriv n f b)) x =
              tipSourceRows P p ν t n b y x := by
  obtain ⟨r,hr,est⟩ := area_bianchi_source lo hi hd le ha hb
  choose D hD loc using fun n : ℕ => est (List.replicate n none)
  obtain ⟨s,K,hs,hK,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) (half_lt_self hd).le
  obtain ⟨a,_,ha',_,full⟩ := area_forcing lo hi hd le ha hb
  refine ⟨min (min r s) (min a capScaleThreshold),fun n => K*D n,
    lt_min (lt_min hr hs) (lt_min ha' capScaleThreshold_pos),fun n => mul_pos hK (hD n),?_⟩
  intro P p small valid t
  have red {c : ℝ} (h : min (min r s) (min a capScaleThreshold) ≤ c) : SmallScale P c :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have base : ∀ b ∈ ball (1:ℝ) (1/2), FrameLaw P p (ν+2) δ (tipSourceRows P p ν t 0 b) := by
    intro b hit
    refine tip_source_frame valid hd ?_ t
    obtain ⟨g,_,read⟩ := full (red ((min_le_right _ _).trans (min_le_left _ _))) valid b hit
    rw [bianchiJetRows_zero]
    intro y x hx z T eq
    rw [← read y x hx,← read z _ (mem_ball_self hd),eq]
  have patch : PatchComparison P p ν α (δ/2) K :=
    comp (red ((min_le_left _ _).trans (min_le_right _ _))) valid
  have nn (n : ℕ) : 0 ≤ D n*P.a^(ν+1) := mul_nonneg (hD n).le (Real.rpow_nonneg P.ha.le _)
  have deriv : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
      HasDerivAt (fun c => tipSourceRows P p ν t n c y x j)
        (tipSourceRows P p ν t (n+1) b y x j) b := by
    intro n b hit y x hx j
    by_cases e : tipAt y = t
    · simp only [tipSourceRows,ite_eq_left e]
      exact bianchiJetRows_deriv sc valid le ν n b hit y x hx j
    · simp only [tipSourceRows,ite_eq_right e,Pi.zero_apply]
      exact hasDerivAt_const b (0:ℝ)
  have bound : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y j,
      Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => tipSourceRows P p ν t n b y x j) (D n*P.a^(ν+1)) := by
    intro n b hit y j
    by_cases e : tipAt y = t
    · simp only [tipSourceRows,ite_eq_left e]
      exact loc n (red ((min_le_left _ _).trans (min_le_left _ _))) (valid y) b hit j
    · simp only [tipSourceRows,ite_eq_right e,Pi.zero_apply]
      refine ⟨nn n,fun _ _ => by simpa using nn n,?_⟩
      intro x _ z _
      rw [sub_zero,abs_zero,mul_zero]
      exact mul_nonneg (nn n) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨f,smooth,spec⟩ := smooth_assembly (F:=tipSourceRows P p ν t)
    (B:=fun n => D n*P.a^(ν+1)) valid hd patch base deriv nn bound
  refine ⟨f,smooth,?_⟩
  intro n b hit
  rw [mul_assoc K]
  exact spec n b hit

end Ricci5.Kummer.RealGeometry
