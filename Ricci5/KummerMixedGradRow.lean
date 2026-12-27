import Ricci5.KummerMixedCylinder
import Ricci5.KummerPeriodGammaBox
import Ricci5.KummerJetGerm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! First covariant derivative as a smooth coefficient row on
the full covector jet. The identity is local in the metric. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Spatial
open LocalMetric (christoffel)
open LocalMetric.ShiftedSlice (gradOne connOne gamma_germ)
set_option synthInstance.maxSize 8192
local instance mgr1 : NormedAddCommGroup FullJet := inferInstance
local instance mgr2 : NormedSpace ℝ FullJet := inferInstance
local instance mgr3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance mgr4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance
local notation "∞" => (⊤ : ℕ∞)

private def atValue (i : I) : FullJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E _)

private def atGrad (i j : I) : FullJet →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : E))).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def gradRow (g : MetricField) (x : E) (i j : I) : FullJet →L[ℝ] ℝ :=
  atGrad i j - ∑ l, christoffel g x l i j • atValue l

theorem gradRow_apply {g G : MetricField} {x : E} {f : E → E}
    (eq : g =ᶠ[𝓝 x] G) (df : DifferentiableAt ℝ f x) (i j : I) :
    gradRow g x i j (fullJet f x) = gradOne G f x i j := by
  have d := ChartCompactness.linear_partial (ContinuousLinearMap.proj j : E →L[ℝ] ℝ) df i
  simp only [gradRow,sub_apply,ContinuousLinearMap.sum_apply,smul_apply,smul_eq_mul,
    gamma_germ eq,gradOne,connOne]
  exact congrArg (fun t => t - ∑ l, christoffel G x l i j * f x l) d.symm

set_option maxHeartbeats 2200000 in
theorem mixed_grad_row {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ ∀ k n : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 < M ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ y,
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c : X → ℝ},
        c u ∈ ball (1:ℝ) (1/2) → ContDiffAt ℝ ∞ c u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) → ∀ i j,
        Mixed (closedBall (p y).center (δ/2)) α k u n
          (fun x v => gradRow (areaProfile (c v,areaLabel P (p y))) x i j) M := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  let F (a : I × I) (z : (ℝ × AreaLabel) × E) := gradRow (areaProfile z.1) z.2 a.1 a.2
  have sm (a : I × I) (z) (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
      ContDiffAt ℝ ∞ (F a) z :=
    contDiffAt_const.sub (ContDiffAt.sum (s:=Finset.univ) fun l _ =>
      (gamma_profile_smooth (g:=areaProfile) (h.smooth z hz) (h.nonsingular z hz)
        l a.1 a.2).smul contDiffAt_const)
  refine ⟨ε,he,?_⟩
  intro k n B bn
  choose D pos get using fun a =>
    mixed_cylinder h.compact h.centers (sm a) hd (by linarith) ha hb bn k n
  obtain ⟨M,upper⟩ := (Set.finite_range D).bddAbove
  have up (a) : D a ≤ M := upper (Set.mem_range_self a)
  refine ⟨M,(pos (0,0)).trans_le (up _),?_⟩
  intro P p small valid y X _ _ u c hit hc bc i j
  have est := get (i,j) _ (areaLabel_mem small (valid y)) (ball_subset_closedBall hit) hc bc
  rw [areaLabel_center] at est
  exact est.mono (Subset.refl _) (up _)

end Ricci5.Kummer.RealGeometry
