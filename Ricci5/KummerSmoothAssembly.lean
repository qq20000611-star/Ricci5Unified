import Ricci5.KummerPatchSourceDerivative
import Ricci5.KummerFrameDerivative
import Ricci5.KummerDerivTower

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From differentiated compatible rows to a smooth map with values
in the original weighted Hölder space. The induction and the norm
estimates use a single fixed atlas for all parameter values. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ K : ℝ}

set_option maxHeartbeats 1600000 in
theorem smooth_assembly {F : ℕ → ℝ → PatchRows} {B : ℕ → ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (comp : PatchComparison P p ν α (δ/2) K)
    (base : ∀ b ∈ ball (1:ℝ) (1/2), FrameLaw P p (ν+2) δ (F 0 b))
    (d : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
      HasDerivAt (fun c => F n c y x j) (F (n+1) b y x j) b)
    (nn : ∀ n, 0 ≤ B n)
    (bound : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y j,
      Box (closedBall (p y).center (δ/2)) (δ/2) α (fun x => F n b y x j) (B n)) :
    ∃ f : ℝ → TestSource P ν α, ContDiffOn ℝ (⊤ : ℕ∞) f (ball (1:ℝ) (1/2)) ∧
      ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n f b‖ ≤ K*B n ∧
      ∀ y, ∀ x ∈ ball (p y).center δ,
        (p y).read P (ν+2) (TestSource.toForm (iteratedDeriv n f b)) x = F n b y x := by
  have law := frame_deriv_all hd base d
  have mk (n : ℕ) (b : ℝ) : ∃ f : TestSource P ν α, b ∈ ball (1:ℝ) (1/2) →
      ‖f‖ ≤ K*B n ∧ ∀ y, ∀ x ∈ ball (p y).center δ,
        (p y).read P (ν+2) (TestSource.toForm f) x = F n b y x := by
    by_cases hit : b ∈ ball (1:ℝ) (1/2)
    · have read := (law n b hit).assemble_eq valid hd
      have patch : PatchBound P p ν α (δ/2) (B n) (assemble valid hd (ν+2) (F n b)) := by
        intro y j
        apply (bound n b hit y j).of_eqOn
        intro x hx
        exact congrFun (read y x (closedBall_subset_ball (half_lt_self hd) hx)).symm j
      have test := comp (nn n) patch
      exact ⟨TestSource.ofBound test,fun _ => ⟨TestSource.ofBound_norm_le test,read⟩⟩
    · exact ⟨0,fun h => (hit h).elim⟩
  choose f hf using mk
  have df : ∀ n b, b ∈ ball (1:ℝ) (1/2) → HasDerivAt (f n) (f (n+1) b) b :=
    fun n => patch_source_deriv (f:=f) hd comp (fun k c hc => (hf k c hc).2) d n
      (nn (n+2)) (bound (n+2))
  obtain ⟨smooth,eq⟩ := deriv_tower isOpen_ball df
  refine ⟨f 0,smooth,?_⟩
  intro n b hb
  rw [eq n hb]
  exact hf n b hb

end Ricci5.Kummer.RealGeometry
