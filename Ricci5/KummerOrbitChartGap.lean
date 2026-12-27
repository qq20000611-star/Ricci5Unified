import Ricci5.KummerOrbitParamGap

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
local instance instChartGapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Labels}
  {f g : Labels → C2 → E} {H J : ℕ → ℕ → ℝ}

theorem ChartJetControl.mono (h : ChartJetControl S f H) (le : ∀ k n, H k n ≤ J k n) :
    ChartJetControl S f J := by
  intro u hu x hx
  refine ⟨(h u hu x hx).1,?_⟩
  intro n t sh len
  obtain ⟨sm,bd⟩ := (h u hu x hx).2 n t sh len
  exact ⟨sm,fun k => (bd k).trans (le k n)⟩

theorem ChartJetControl.germ (h : ChartJetControl S f H) (op : IsOpen S)
    (eq : ∀ u ∈ S, EqOn (g u) (f u) (ball (0:C2) (1/4))) :
    ChartJetControl S g H := by
  intro u hu x hx
  refine ⟨(h u hu x hx).1.congr_of_eventuallyEq
    ((eq u hu).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)),?_⟩
  intro n t sh len
  have d : LabelBounds (fun a => jetList t (f a) x) u (fun k => H k n) :=
    (h u hu x hx).2 n t sh len
  apply d.germ
  filter_upwards [op.mem_nhds hu] with a ha
  exact (jet_germ t ((eq a ha).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).self_of_nhds

def chartJetLift (f : Labels → C2 → E) (v : C2) (a : Labels) (x : C2) :=
  (f a x,along v (f a) x)

def chartJetLiftCost (H : ℕ → ℕ → ℝ) (k n : ℕ) := max (H k n) (H k (n+1))

theorem ChartJetControl.lift (h : ChartJetControl S f H) (op : IsOpen S)
    {v : C2} (hv : ‖v‖ ≤ 1) :
    ChartJetControl S (chartJetLift f v) (chartJetLiftCost H) :=
  h.prod (h.direction hv) op

theorem ChartJetControl.lift_sub (h : ChartJetControl S f H) (b : ChartJetControl S g H)
    {δ : ℝ} (dp : 0 < δ) (d : ChartJetControl S (f-g) (fun k n => J k n * δ))
    (op : IsOpen S) {v : C2} (hv : ‖v‖ ≤ 1) :
    ChartJetControl S (chartJetLift f v - chartJetLift g v) (fun k n => chartJetLiftCost J k n * δ) := by
  apply ((d.lift op hv).mono (J:=fun k n => chartJetLiftCost J k n * δ) ?_).germ op
  · intro a ha x hx
    simp only [chartJetLift,along,Pi.sub_apply,
      fderiv_sub ((h a ha x hx).1.differentiableAt (by simp)) ((b a ha x hx).1.differentiableAt (by simp))]
    rfl
  intro k n
  exact (max_mul_of_nonneg _ _ dp.le).ge

theorem ChartJetControl.push_gap {φ : E → F} {K : Set E}
    (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w)
    (h : ChartJetControl S f H) (b : ChartJetControl S g H)
    (mem : ∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), f u x ∈ K ∧ g u x ∈ K)
    (op : IsOpen S) {u} (hu : u ∈ S) {x} (hx : x ∈ ball (0:C2) (1/4)) (v : C2) (t : List C2) :
    (fun a => jetList (v::t) (φ ∘ f a - φ ∘ g a) x) =ᶠ[𝓝 u]
      fun a => jetList t (jetPush φ ∘ chartJetLift f v a - jetPush φ ∘ chartJetLift g v a) x := by
  filter_upwards [op.mem_nhds hu] with a ha
  apply (jet_germ t (B:=along v (φ ∘ f a - φ ∘ g a)) _).self_of_nhds
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have p := ((sm _ (mem a ha y hy).1).differentiableAt (by simp)).hasFDerivAt.comp y
    ((h a ha y hy).1.differentiableAt (by simp)).hasFDerivAt
  have q := ((sm _ (mem a ha y hy).2).differentiableAt (by simp)).hasFDerivAt.comp y
    ((b a ha y hy).1.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (p.sub q).fderiv v


theorem chart_gap_order [FiniteDimensional ℝ E] {K : Set E} {φ : E → F}
    (cp : IsCompact K) (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w)
    (H J : ℕ → ℕ → ℝ) (n : ℕ) :
    ∃ B : ℕ → ℝ, ∀ {S : Set Labels} {f g : Labels → C2 → E} {δ : ℝ}, IsOpen S → 0 < δ →
      ChartJetControl S f H → ChartJetControl S g H →
      ChartJetControl S (f-g) (fun k m => J k m * δ) →
      (∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), f u x ∈ K ∧ g u x ∈ K) →
      ∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), ∀ t, Short t → t.length ≤ n →
        ∀ k, ‖iteratedFDeriv ℝ k (fun a => jetList t (φ ∘ f a - φ ∘ g a) x) u‖ ≤ B k * δ := by
  induction n generalizing E H J with
  | zero =>
    choose B bd using label_gap_order cp sm (fun k => H k 0) (fun k => J k 0)
    refine ⟨B,?_⟩
    intro S f g δ _ dp h b d mem u hu x hx t _ le k
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    have hs : Short [] := by simp [Short]
    exact bd k (f:=fun a => f a x) (g:=fun a => g a x) dp (mem u hu x hx).1 (mem u hu x hx).2
      ((h u hu x hx).2 0 [] hs le_rfl) ((b u hu x hx).2 0 [] hs le_rfl)
      ((d u hu x hx).2 0 [] hs le_rfl)
  | succ n ih =>
    obtain ⟨A,low⟩ := ih cp sm H J
    have compact := cp.prod (isCompact_closedBall (0:E) (H 0 1))
    obtain ⟨B,high⟩ := ih (φ:=jetPush φ) compact (fun _ h => jetPush_smooth (sm _ h.1))
      (chartJetLiftCost H) (chartJetLiftCost J)
    refine ⟨fun k => max (A k) (B k),?_⟩
    intro S f g δ op dp h b d mem u hu x hx t sh le k
    cases t with
    | nil =>
      exact (low op dp h b d mem u hu x hx [] sh (Nat.zero_le n) k).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dp.le)
    | cons v t =>
      obtain ⟨hv,ht⟩ : ‖v‖ ≤ 1 ∧ Short t := by simpa [Short] using sh
      have eq := h.push_gap sm b mem op hu hx v t
      rw [(eq.iteratedFDeriv ℝ k).self_of_nhds]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) dp.le)
      apply high op dp (h.lift op hv) (b.lift op hv) (h.lift_sub b dp d op hv) _ u hu x hx t ht
        (Nat.le_of_succ_le_succ le) k
      intro a ha y hy
      exact ⟨⟨(mem a ha y hy).1,mem_closedBall_zero_iff.mpr ((h.direction hv).value ha hy)⟩,
        ⟨(mem a ha y hy).2,mem_closedBall_zero_iff.mpr ((b.direction hv).value ha hy)⟩⟩


theorem ChartJetControl.sub (a : ChartJetControl S f H) (b : ChartJetControl S g J)
    (op : IsOpen S) : ChartJetControl S (f-g) (fun k n => H k n + J k n) := by
  intro u hu x hx
  refine ⟨(a u hu x hx).1.sub (b u hu x hx).1,?_⟩
  intro n t sh le
  obtain ⟨p,h⟩ := (a u hu x hx).2 n t sh le
  obtain ⟨q,j⟩ := (b u hu x hx).2 n t sh le
  have e : (fun v => jetList t ((f-g) v) x) =ᶠ[𝓝 u]
      (fun v => jetList t (f v) x) - (fun v => jetList t (g v) x) := by
    filter_upwards [op.mem_nhds hu] with v hv
    exact jet_sub_finite ((a v hv x hx).1.of_le (by simp)) ((b v hv x hx).1.of_le (by simp)) t le
  refine ⟨(p.sub q).congr_of_eventuallyEq e,?_⟩
  intro k
  rw [(e.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_sub_apply (p.of_le (by simp)) (q.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (h k) (j k))

theorem chart_gap [FiniteDimensional ℝ E] {K : Set E} {φ : E → F}
    (cp : IsCompact K) (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w)
    (H J : ℕ → ℕ → ℝ) :
    ∃ B : ℕ → ℕ → ℝ, ∀ {S : Set Labels} {f g : Labels → C2 → E} {δ : ℝ}, IsOpen S → 0 < δ →
      ChartJetControl S f H → ChartJetControl S g H →
      ChartJetControl S (f-g) (fun k m => J k m * δ) →
      (∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), f u x ∈ K ∧ g u x ∈ K) →
      ChartJetControl S (fun a => φ ∘ f a - φ ∘ g a) (fun k m => B k m * δ) := by
  choose B bd using chart_gap_order cp sm H J
  obtain ⟨_,post⟩ := chart_post cp sm H
  refine ⟨fun k m => B m k,?_⟩
  intro S f g δ op dp h b d mem u hu x hx
  have r := (post op h (fun a ha y hy => (mem a ha y hy).1)).sub
    (post op b (fun a ha y hy => (mem a ha y hy).2)) op
  exact ⟨(r u hu x hx).1,fun m t sh le => ⟨((r u hu x hx).2 m t sh le).1,
    bd m op dp h b d mem u hu x hx t sh le⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
