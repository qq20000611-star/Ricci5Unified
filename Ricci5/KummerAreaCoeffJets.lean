import Ricci5.KummerAreaCoefficients
import Ricci5.KummerSlopeFields
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Successive parameter derivatives of the coefficients of the rough
Laplacian. Compactness uses a fixed cylinder of chart labels for every
order. Only the bound is allowed to depend on the order. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance areaDerivCoeffJet1 : NormedAddCommGroup FullJet := inferInstance
local instance areaDerivCoeffJet2 : NormedSpace ℝ FullJet := inferInstance
local instance areaDerivCoeffJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance areaDerivCoeffJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

theorem cylinder_param_smooth {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (ℝ × X) × E → V} {z : (ℝ × X) × E} (h : ContDiffAt ℝ (⊤ : ℕ∞) f z)
    (n : ℕ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × X) × E =>
      iteratedDeriv n (fun c => f ((c,w.1.2),w.2)) w.1.1) z := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; exact h
  | succ n ih =>
    let G (w : (ℝ × X) × E) := iteratedDeriv n (fun c => f ((c,w.1.2),w.2))
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry G) (z,z.1.1) :=
      ih.comp (z,z.1.1)
        ((contDiffAt_snd.prodMk (contDiffAt_snd.comp _
          (contDiffAt_fst.comp _ contDiffAt_fst))).prodMk
          (contDiffAt_snd.comp _ contDiffAt_fst))
    have a : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × X) × E => w.1.1) z :=
      contDiffAt_fst.comp _ contDiffAt_fst
    simp_rw [iteratedDeriv_succ]
    exact (hg.fderiv a (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))

def areaCoeffJet (P : BackgroundScale) (p : Resolved → SchauderPatch) (n : ℕ) (b : ℝ) :
    JetRows := fun y j x =>
  iteratedDeriv n (fun c => roughCLM (areaProfile (c,areaLabel P (p y))) 1 j x) b

set_option maxHeartbeats 1200000 in
theorem SmoothMetricBox.coeff_jets {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ j : I, ∀ x ∈ closedBall (o q) δ,
      let f := fun x c => roughCLM (g (c,q)) 1 j x
      HasDerivAt (iteratedDeriv n (f x)) (iteratedDeriv (n+1) (f x) b) b ∧
      ‖iteratedDeriv n (f x) b‖ ≤ M ∧ ∀ z ∈ closedBall (o q) δ,
        ‖iteratedDeriv n (f x) b - iteratedDeriv n (f z) b‖ ≤ M * dist x z := by
  let F (j : I) (w : (ℝ × X) × E) :=
    iteratedDeriv n (fun c => roughCLM (g (c,w.1.2)) 1 j w.2) w.1.1
  have sm (j : I) (w : (ℝ × X) × E) (hw : w ∈ chartCylinder S o t ρ δ) :
      ContDiffAt ℝ 1 (F j) w :=
    (cylinder_param_smooth (roughCLM_parametric_smooth (m:=g)
      (h.smooth w hw) (h.nonsingular w hw) 1 j) n).of_le (by simp)
  choose A pos val _ space using fun j : I => cylinder_bound h.compact h.centers (sm j)
  obtain ⟨M,upper⟩ := (Set.finite_range A).bddAbove
  have up (j : I) : A j ≤ M := upper (Set.mem_range_self j)
  refine ⟨M,(pos 0).trans_le (up 0),?_⟩
  intro q hq b hb j x hx
  refine ⟨?_,(val j ((b,q),x) ⟨hb,hq,hx⟩).trans (up j),?_⟩
  · rw [iteratedDeriv_succ]
    have sl : ContDiffAt ℝ 1 (fun c : ℝ => ((c,q),x)) b :=
      (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
    exact (((sm j ((b,q),x) ⟨hb,hq,hx⟩).comp b sl).differentiableAt (by simp)).hasDerivAt
  · intro z hz
    exact (space j q hq b hb x hx z hz).trans (mul_le_mul_of_nonneg_right (up j) dist_nonneg)

set_option maxHeartbeats 1200000 in
theorem area_coeff_jets {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < M n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y j,
      (∀ x ∈ ball (p y).center δ, HasDerivAt (fun c => areaCoeffJet P p n c y j x)
        (areaCoeffJet P p (n+1) b y j x) b) ∧
      (∀ x ∈ closedBall (p y).center (δ/2), ‖areaCoeffJet P p n b y j x‖ ≤ M n ∧
        ∀ z ∈ closedBall (p y).center (δ/2),
          ‖areaCoeffJet P p n b y j x - areaCoeffJet P p n b y j z‖ ≤ M n * dist x z ^ α) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  choose M pos bound using (box hd le).coeff_jets
  refine ⟨ε,M,he,pos,?_⟩
  intro P p small valid n b hit y j
  have est := bound n (areaLabel P (p y)) (areaLabel_mem small (valid y))
    b (ball_subset_closedBall hit) j
  rw [areaLabel_center] at est
  have incl := closedBall_subset_closedBall (x:=(p y).center) (half_lt_self hd).le
  refine ⟨fun x hx => (est x (ball_subset_closedBall hx)).1,?_⟩
  intro x hx
  refine ⟨(est x (incl hx)).2.1,?_⟩
  intro z hz
  have size : dist x z ≤ 1 := by
    linarith [dist_triangle_right x z (p y).center,mem_closedBall.mp hx,mem_closedBall.mp hz]
  have pw : dist x z ≤ dist x z ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
  exact ((est x (incl hx)).2.2 z (incl hz)).trans (mul_le_mul_of_nonneg_left pw (pos n).le)

end Ricci5.Kummer.RealGeometry
