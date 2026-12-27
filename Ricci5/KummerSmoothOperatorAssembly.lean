import Ricci5.KummerAssemblyOperator
import Ricci5.KummerOperatorTaylor
import Ricci5.KummerSmoothAssembly

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth family of compatible rows linear in the trial field
defines a smooth operator-valued map. The Taylor estimate takes place
in operator norm, uniformly on the unit ball of the trial space. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ K : ℝ}

set_option maxHeartbeats 2500000 in
theorem smooth_operator_assembly {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → ℝ → X → PatchRows} {M : ℕ → ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (comp : PatchComparison P p ν α (δ/2) K) (hk : 0 ≤ K)
    (base : ∀ u, ∀ b ∈ ball (1:ℝ) (1/2), FrameLaw P p (ν+2) δ (F 0 b u))
    (d : ∀ u n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
      HasDerivAt (fun c => F n c u y x j) (F (n+1) b u y x j) b)
    (hm : ∀ n, 0 ≤ M n)
    (bound : ∀ u n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y j,
      Box (closedBall (p y).center (δ/2)) (δ/2) α (fun x => F n b u y x j) (M n * ‖u‖))
    (lin : ∀ n b y, ∀ x ∈ ball (p y).center δ, ∀ j, ∃ L : X →ₗ[ℝ] ℝ,
      ∀ u, L u = F n b u y x j) :
    ∃ A : ℝ → X →L[ℝ] TestSource P ν α, ContDiffOn ℝ (⊤ : ℕ∞) A (ball (1:ℝ) (1/2)) ∧
      ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n A b‖ ≤ K*M n ∧
        ∀ u y, ∀ x ∈ ball (p y).center δ,
          (p y).read P (ν+2) (TestSource.toForm (iteratedDeriv n A b u)) x = F n b u y x := by
  choose f _ spec using fun u => smooth_assembly (F:=fun n b => F n b u)
    (B:=fun n => M n * ‖u‖) valid hd comp (base u) (d u)
    (fun n => mul_nonneg (hm n) (norm_nonneg _)) (bound u)
  obtain ⟨A,hA⟩ := assembly_operator (F:=F) (B:=fun n => K*M n) valid hd
    (fun u n => iteratedDeriv n (f u)) (fun u n b hit => (spec u n b hit).2)
    (fun u n b hit => by rw [mul_assoc K]; exact (spec u n b hit).1)
    (fun n => mul_nonneg hk (hm n)) lin
  have read (u : X) (n : ℕ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2)) (y : Resolved) (x : E)
      (hx : x ∈ ball (p y).center δ) :
      (p y).read P (ν+2) (TestSource.toForm (A n b u)) x = F n b u y x := by
    rw [(hA n b hit).2 u]
    exact (spec u n b hit).2 y x hx
  have da : ∀ n b, b ∈ ball (1:ℝ) (1/2) → HasDerivAt (A n) (A (n+1) b) b :=
    fun n => patch_operator_deriv (F:=F) hd comp hk read d n (hm (n+2))
      (fun u => bound u (n+2))
  obtain ⟨smooth,eq⟩ := deriv_tower isOpen_ball da
  refine ⟨A 0,smooth,?_⟩
  intro n b hit
  rw [eq n hit]
  exact ⟨(hA n b hit).1,fun u => read u n b hit⟩

end Ricci5.Kummer.RealGeometry
