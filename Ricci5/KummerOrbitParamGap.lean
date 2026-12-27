import Ricci5.KummerOrbitTailContinuity

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instParamGapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Labels} {f g : Labels → E}
  {H J : ℕ → ℝ}

def LabelBounds (f : Labels → E) (u : Labels) (H : ℕ → ℝ) :=
  ContDiffAt ℝ ∞ f u ∧ ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ H n

def labelLift (f : Labels → E) (a : Labels) := (f a,fderiv ℝ f a)

def labelLiftCost (H : ℕ → ℝ) (n : ℕ) := max (H n) (H (n+1))

theorem LabelBounds.value (h : LabelBounds f u H) : ‖f u‖ ≤ H 0 := by
  simpa only [norm_iteratedFDeriv_zero] using h.2 0

theorem LabelBounds.germ (h : LabelBounds f u H) (e : g =ᶠ[𝓝 u] f) :
    LabelBounds g u H := by
  refine ⟨h.1.congr_of_eventuallyEq e,?_⟩
  intro n
  rw [(e.iteratedFDeriv ℝ n).self_of_nhds]
  exact h.2 n

theorem LabelBounds.lift (h : LabelBounds f u H) :
    LabelBounds (labelLift f) u (labelLiftCost H) := by
  have d := h.1.fderiv_right (m:=∞) (by simp)
  refine ⟨h.1.prodMk d,?_⟩
  intro n
  unfold labelLift
  rw [iteratedFDeriv_prodMk h.1 d (by simp),ContinuousMultilinearMap.opNorm_prod,
    norm_iteratedFDeriv_fderiv]
  exact max_le_max (h.2 n) (h.2 (n+1))

theorem LabelBounds.lift_sub (h : LabelBounds f u H) (b : LabelBounds g u H)
    {δ : ℝ} (dp : 0 < δ) (d : LabelBounds (f-g) u (fun k => J k * δ)) :
    LabelBounds (labelLift f - labelLift g) u (fun k => labelLiftCost J k * δ) := by
  have c : (fun k => labelLiftCost J k * δ) = labelLiftCost (fun k => J k * δ) := by
    funext k
    exact max_mul_of_nonneg _ _ dp.le
  rw [c]
  apply d.lift.germ
  filter_upwards [(h.1.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
    (b.1.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with a ha hb
  have df := (ha.differentiableAt (by simp)).hasFDerivAt.sub (hb.differentiableAt (by simp)).hasFDerivAt
  simp only [labelLift,Pi.sub_apply,df.fderiv]
  rfl

def labelPush (φ : E → F) (z : E × (Labels →L[ℝ] E)) :=
  (fderiv ℝ φ z.1).comp z.2

theorem labelPush_reg {φ : E → F} {z : E × (Labels →L[ℝ] E)}
    (h : ContDiffAt ℝ ∞ φ z.1) : ContDiffAt ℝ ∞ (labelPush φ) z :=
  ((h.fderiv_right (m:=∞) (by simp)).comp z contDiffAt_fst).clm_comp contDiffAt_snd

theorem labelPush_eq {φ : E → F} (h : ContDiffAt ℝ ∞ f u)
    (p : ContDiffAt ℝ ∞ φ (f u)) :
    fderiv ℝ (φ ∘ f) =ᶠ[𝓝 u] labelPush φ ∘ labelLift f := by
  filter_upwards [(h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
    h.continuousAt.eventually ((p.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
    with a ha hp
  exact fderiv_comp a (hp.differentiableAt (by simp)) (ha.differentiableAt (by simp))


/-- A compact range suffices. It need not be convex, nor must the segment
between the two values consist of definite triples. -/
theorem label_gap_order [FiniteDimensional ℝ E] {K : Set E} {φ : E → F}
    (cp : IsCompact K) (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x)
    (H J : ℕ → ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ {f g : Labels → E} {u : Labels} {δ : ℝ}, 0 < δ →
      f u ∈ K → g u ∈ K → LabelBounds f u H → LabelBounds g u H →
      LabelBounds (f-g) u (fun k => J k * δ) →
      ‖iteratedFDeriv ℝ n (φ ∘ f - φ ∘ g) u‖ ≤ B * δ := by
  induction n generalizing E F H J with
  | zero =>
    have lip : LocallyLipschitzOn K φ := by
      intro x hx
      obtain ⟨D,t,ht,bd⟩ := ((sm x hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
      exact ⟨D,t,mem_nhdsWithin_of_mem_nhds ht,bd⟩
    obtain ⟨L,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp lip
    refine ⟨L * J 0,?_⟩
    intro f g u δ _ fm gm _ _ dg
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply,Function.comp_apply,Function.comp_apply,
      ←dist_eq_norm,mul_assoc]
    exact (h.dist_le_mul _ fm _ gm).trans
      (mul_le_mul_of_nonneg_left (by rw [dist_eq_norm];exact dg.value) L.coe_nonneg)
  | succ n ih =>
    have compact := cp.prod (isCompact_closedBall (0:Labels →L[ℝ] E) (H 1))
    obtain ⟨B,bd⟩ := ih (φ:=labelPush φ) compact (fun _ h => labelPush_reg (sm _ h.1))
      (labelLiftCost H) (labelLiftCost J)
    refine ⟨B,?_⟩
    intro f g u δ dp fm gm hf hg dg
    have mem {q : Labels → E} (m : q u ∈ K) (a : LabelBounds q u H) :
        labelLift q u ∈ K ×ˢ closedBall (0:Labels →L[ℝ] E) (H 1) := by
      refine ⟨m,mem_closedBall_zero_iff.mpr ?_⟩
      have e : ‖iteratedFDeriv ℝ 0 (fderiv ℝ q) u‖ ≤ H 1 := by
        rw [norm_iteratedFDeriv_fderiv]
        exact a.2 1
      rwa [norm_iteratedFDeriv_zero] at e
    have fv := sm _ fm
    have gv := sm _ gm
    have e : fderiv ℝ (φ ∘ f - φ ∘ g) =ᶠ[𝓝 u]
        labelPush φ ∘ labelLift f - labelPush φ ∘ labelLift g := by
      have a := fv.comp u hf.1
      have b := gv.comp u hg.1
      filter_upwards [labelPush_eq hf.1 fv,labelPush_eq hg.1 gv,
        (a.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
        (b.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with v ef eg af ag
      rw [fderiv_sub (af.differentiableAt (by simp)) (ag.differentiableAt (by simp)),
        ef,eg,Pi.sub_apply]
    rw [←norm_iteratedFDeriv_fderiv,(e.iteratedFDeriv ℝ n).self_of_nhds]
    exact bd dp (mem fm hf) (mem gm hg) hf.lift hg.lift (hf.lift_sub hg dp dg)

end Ricci5.Kummer.Forms.IndependentMarking
