import Ricci5.KummerOrbitControlledModes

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
local instance instChartJetPostTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Labels}
    {f : Labels → C2 → E} {g : Labels → C2 → F} {H J : ℕ → ℕ → ℝ}

theorem ChartJetControl.prod (a : ChartJetControl S f H) (b : ChartJetControl S g J)
    (op : IsOpen S) :
    ChartJetControl S (fun u x => (f u x,g u x)) (fun k n => max (H k n) (J k n)) := by
  intro u hu x hx
  refine ⟨(a u hu x hx).1.prodMk (b u hu x hx).1,?_⟩
  intro n t sh le
  obtain ⟨p,h⟩ := (a u hu x hx).2 n t sh le
  obtain ⟨q,j⟩ := (b u hu x hx).2 n t sh le
  have e : (fun v => jetList t (fun y => (f v y,g v y)) x) =ᶠ[𝓝 u]
      fun v => (jetList t (f v) x,jetList t (g v) x) := by
    filter_upwards [op.mem_nhds hu] with v hv
    exact jet_prod_finite ((a v hv x hx).1.of_le (by simp)) ((b v hv x hx).1.of_le (by simp)) t le
  refine ⟨(p.prodMk q).congr_of_eventuallyEq e,?_⟩
  intro k
  rw [(e.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_prodMk p q (by simp)]
  rw [ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (h k) (j k)

theorem ChartJetControl.direction (h : ChartJetControl S f H) {v : C2} (hv : ‖v‖ ≤ 1) :
    ChartJetControl S (fun u => along v (f u)) (fun k n => H k (n+1)) := by
  intro u hu x hx
  refine ⟨jet_smooth [v] (h u hu x hx).1,?_⟩
  intro n t sh le
  exact (h u hu x hx).2 (n+1) (v::t) (by simp [Short] at sh ⊢;exact ⟨hv,sh⟩)
    (by simpa using le)

theorem ChartJetControl.value (h : ChartJetControl S f H) {u : Labels} (hu : u ∈ S)
    {x : C2} (hx : x ∈ ball (0:C2) (1/4)) : ‖f u x‖ ≤ H 0 0 := by
  simpa only [jetList,norm_iteratedFDeriv_zero] using
    ((h u hu x hx).2 0 [] (by simp [Short]) le_rfl).2 0

def jetPush (φ : E → F) (p : E × E) := fderiv ℝ φ p.1 p.2

theorem jetPush_smooth {φ : E → F} {p : E × E} (sm : ContDiffAt ℝ ∞ φ p.1) :
    ContDiffAt ℝ ∞ (jetPush φ) p :=
  ((sm.fderiv_right (m:=∞) (by simp)).comp p contDiffAt_fst).clm_apply contDiffAt_snd

theorem ChartJetControl.push {φ : E → F} {K : Set E}
    (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w)
    (h : ChartJetControl S f H) (mem : ∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), f u x ∈ K)
    (op : IsOpen S) {u} (hu : u ∈ S) {x} (hx : x ∈ ball (0:C2) (1/4)) (v : C2) (t : List C2) :
    (fun a => jetList (v::t) (φ ∘ f a) x) =ᶠ[𝓝 u]
      fun a => jetList t (fun y => jetPush φ (f a y,along v (f a) y)) x := by
  filter_upwards [op.mem_nhds hu] with a ha
  apply (jet_germ t (B:=along v (φ ∘ f a)) _).self_of_nhds
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [along,fderiv_comp y ((sm _ (mem a ha y hy)).differentiableAt (by simp))
    ((h a ha y hy).1.differentiableAt (by simp))]
  rfl


theorem chart_post_order [FiniteDimensional ℝ E] {φ : E → F} {K : Set E}
    (cp : IsCompact K) (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w) (H : ℕ → ℕ → ℝ) (n : ℕ) :
    ∃ B : ℕ → ℝ, ∀ {S : Set Labels} {f : Labels → C2 → E}, IsOpen S →
      ChartJetControl S f H → (∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), f u x ∈ K) →
      ∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), ∀ t, Short t → t.length ≤ n →
        ContDiffAt ℝ ∞ (fun a => jetList t (φ ∘ f a) x) u ∧
          ∀ j, ‖iteratedFDeriv ℝ j (fun a => jetList t (φ ∘ f a) x) u‖ ≤ B j := by
  induction n generalizing E K φ H with
  | zero =>
    choose C bd using fun j => cp.exists_bound_of_continuousOn (f:=iteratedFDeriv ℝ j φ)
      (fun w hw => ((sm w hw).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    refine ⟨frechetCompCost (fun i => H i 0) C,?_⟩
    intro S f _ h mem u hu x hx t _ len
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    obtain ⟨a,b⟩ := (h u hu x hx).2 0 [] (by simp [Short]) le_rfl
    have v := sm _ (mem u hu x hx)
    exact ⟨v.comp (f:=fun w => f w x) u a,
      frechet_comp_bound (f:=fun w => f w x) a v b (fun j => bd j _ (mem u hu x hx))⟩
  | succ n ih =>
    obtain ⟨A,lo⟩ := ih cp sm H
    have hc := cp.prod (isCompact_closedBall (0:E) (H 0 1))
    obtain ⟨B,hi⟩ := ih (φ:=jetPush φ) hc (fun w hw => jetPush_smooth (sm _ hw.1))
      (fun k j => max (H k j) (H k (j+1)))
    refine ⟨fun j => max (A j) (B j),?_⟩
    intro S f op h mem u hu x hx t sh len
    cases t with
    | nil =>
      obtain ⟨a,b⟩ := lo op h mem u hu x hx [] sh (Nat.zero_le n)
      exact ⟨a,fun j => (b j).trans (le_max_left _ _)⟩
    | cons v t =>
      obtain ⟨hv,ht⟩ : ‖v‖ ≤ 1 ∧ Short t := by simpa [Short] using sh
      have p := h.direction hv
      have m (a) (ha : a ∈ S) (y) (hy : y ∈ ball (0:C2) (1/4)) :
          (f a y,along v (f a) y) ∈ K ×ˢ closedBall (0:E) (H 0 1) :=
        ⟨mem a ha y hy,mem_closedBall_zero_iff.mpr (p.value ha hy)⟩
      obtain ⟨a,b⟩ := hi op (h.prod p op) m u hu x hx t ht (Nat.le_of_succ_le_succ len)
      have eq := h.push sm mem op hu hx v t
      refine ⟨a.congr_of_eventuallyEq eq,?_⟩
      intro j
      rw [(eq.iteratedFDeriv ℝ j).self_of_nhds]
      exact (b j).trans (le_max_right _ _)

theorem chart_post [FiniteDimensional ℝ E] {φ : E → F} {K : Set E}
    (cp : IsCompact K) (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w) (H : ℕ → ℕ → ℝ) :
    ∃ B : ℕ → ℕ → ℝ, ∀ {S : Set Labels} {f : Labels → C2 → E}, IsOpen S →
      ChartJetControl S f H → (∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), f u x ∈ K) →
      ChartJetControl S (fun a => φ ∘ f a) B := by
  choose B h using chart_post_order cp sm H
  refine ⟨fun j n => B n j,?_⟩
  intro S f op ctrl mem u hu x hx
  exact ⟨(sm _ (mem u hu x hx)).comp x (ctrl u hu x hx).1,fun n => h n op ctrl mem u hu x hx⟩

end Ricci5.Kummer.Forms.IndependentMarking
