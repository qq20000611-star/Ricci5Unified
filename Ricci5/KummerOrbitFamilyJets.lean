import Ricci5.KummerOrbitChartGap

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
local instance instFamilyJetsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Labels}
  {H : ℕ → ℕ → ℝ} {f : Labels → C2 → E}

theorem ChartJetControl.smul (h : ChartJetControl S f H) (op : IsOpen S) (c : ℝ) :
    ChartJetControl S (fun a => c • f a) (fun k n => H k n * |c|) := by
  intro a ha x hx
  refine ⟨(h a ha x hx).1.const_smul c,?_⟩
  intro n t sh le
  obtain ⟨sm,bd⟩ := (h a ha x hx).2 n t sh le
  let L := c • ContinuousLinearMap.id ℝ E
  have eq : (fun v => jetList t (c • f v) x) =ᶠ[𝓝 a] c • (fun v => jetList t (f v) x) := by
    filter_upwards [op.mem_nhds ha] with v hv
    exact jet_linear t L (h v hv x hx).1
  refine ⟨(sm.const_smul c).congr_of_eventuallyEq eq,?_⟩
  intro k
  rw [(eq.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_const_smul_apply (sm.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (bd k) (abs_nonneg _)

theorem chart_constant_space {g : Labels → E} {J : ℕ → ℝ}
    (h : ∀ u ∈ S, LabelBounds g u J) :
    ChartJetControl S (fun a _ => g a) (fun k _ => J k) := by
  intro u hu x _
  refine ⟨contDiffAt_const,?_⟩
  intro n t _ _
  cases t with
  | nil => exact h u hu
  | cons v t =>
    have z : (fun a => jetList (v::t) (fun _ => g a) x) = (0 : Labels → E) := by
      funext a
      rw [jetList,show along v (fun _ => g a) = 0 by funext y;simp [along],jet_zero]
      rfl
    rw [z]
    refine ⟨contDiffAt_const,fun k => ?_⟩
    have kp := (norm_nonneg _).trans ((h u hu).2 k)
    cases k with
    | zero => simpa using kp
    | succ k =>
      change ‖iteratedFDeriv ℝ (k+1) (fun _ : Labels => (0:E)) u‖ ≤ _
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      exact kp

def FamilyJets (S : Set Labels) (δ : ι → ℝ) (U : ι → Labels → C2 → E) : Prop :=
  ∃ H : ℕ → ℕ → ℝ, ∀ i, ChartJetControl S (U i) (fun k n => H k n * δ i)

variable {δ η : ι → ℝ} {U V : ι → Labels → C2 → E} {W : ι → Labels → C2 → F}

theorem family_unit (h : ∀ i, ChartJetControl S (U i) H) :
    FamilyJets S (fun _ => 1) U := by
  exact ⟨H,fun i => by simpa using h i⟩

theorem FamilyJets.unit_data (h : FamilyJets S (fun _ => 1) U) :
    ∃ H, ∀ i, ChartJetControl S (U i) H := by
  obtain ⟨H,b⟩ := h
  exact ⟨H,fun i => by simpa using b i⟩

theorem FamilyJets.grow (h : FamilyJets S δ U) (dp : ∀ i, 0 ≤ δ i) (le : ∀ i, δ i ≤ η i) :
    FamilyJets S η U := by
  obtain ⟨H,b⟩ := h
  refine ⟨fun k n => |H k n|,fun i => (b i).mono fun k n => ?_⟩
  exact mul_le_mul (le_abs_self _) (le i) (dp i) (abs_nonneg _)

theorem FamilyJets.congr (h : FamilyJets S δ U) (op : IsOpen S)
    (e : ∀ i u, u ∈ S → ∀ x ∈ ball (0:C2) (1/4), V i u x = U i u x) :
    FamilyJets S δ V := by
  obtain ⟨H,b⟩ := h
  exact ⟨H,fun i => (b i).germ op (fun a ha => fun x hx => e i a ha x hx)⟩

theorem FamilyJets.reindex {κ : Type} (h : FamilyJets S δ U) (r : κ → ι) :
    FamilyJets S (δ ∘ r) (U ∘ r) := by
  obtain ⟨H,b⟩ := h
  exact ⟨H,fun i => b (r i)⟩

theorem FamilyJets.sub (h : FamilyJets S δ U) (b : FamilyJets S δ V) (op : IsOpen S) :
    FamilyJets S δ (fun i => U i - V i) := by
  obtain ⟨H,hd⟩ := h
  obtain ⟨B,bd⟩ := b
  exact ⟨fun k n => H k n + B k n,fun i => by
    simp only [add_mul]
    exact (hd i).sub (bd i) op⟩

theorem FamilyJets.add (h : FamilyJets S δ U) (b : FamilyJets S δ V) (op : IsOpen S) :
    FamilyJets S δ (fun i => U i + V i) := by
  obtain ⟨H,hd⟩ := h
  obtain ⟨B,bd⟩ := b
  exact ⟨fun k n => H k n + B k n,fun i => by
    simp only [add_mul]
    exact (hd i).add (bd i) op⟩

theorem FamilyJets.pair (h : FamilyJets S δ U) (b : FamilyJets S δ W) (op : IsOpen S)
    (dp : ∀ i, 0 ≤ δ i) :
    FamilyJets S δ (fun i u x => (U i u x,W i u x)) := by
  obtain ⟨H,hd⟩ := h
  obtain ⟨B,bd⟩ := b
  refine ⟨fun k n => max (H k n) (B k n),fun i => ?_⟩
  simp only [max_mul_of_nonneg _ _ (dp i)]
  exact (hd i).prod (bd i) op


theorem FamilyJets.smul (h : FamilyJets S δ U) (op : IsOpen S) (t : ι → ℝ) :
    FamilyJets S (fun i => δ i * |t i|) (fun i a => t i • U i a) := by
  obtain ⟨H,b⟩ := h
  refine ⟨H,fun i => ?_⟩
  simpa only [mul_assoc] using (b i).smul op (t i)

theorem FamilyJets.scale (h : FamilyJets S (fun _ => 1) U) (op : IsOpen S)
    {t : ι → ℝ} (le : ∀ i, |t i| ≤ δ i) :
    FamilyJets S δ (fun i a => t i • U i a) :=
  (h.smul op t).grow (fun _ => by positivity) (fun i => by simpa using le i)

theorem FamilyJets.normalize (h : FamilyJets S δ U) (op : IsOpen S) (dp : ∀ i, 0 < δ i) :
    FamilyJets S (fun _ => 1) (fun i a => (δ i)⁻¹ • U i a) := by
  obtain ⟨H,b⟩ := h
  exact family_unit fun i => (b i).normalize op (dp i)

theorem FamilyJets.contract (h : FamilyJets S δ U) (op : IsOpen S) :
    FamilyJets S δ (fun i a => U i a ∘ modeContraction) := by
  obtain ⟨H,b⟩ := h
  exact ⟨H,fun i => (b i).contract op⟩

theorem FamilyJets.bounded (h : FamilyJets S (fun _ => 1) U) :
    ∃ L : ℝ, ∀ i u, u ∈ S → ∀ x ∈ ball (0:C2) (1/4), U i u x ∈ closedBall (0:E) L := by
  obtain ⟨H,b⟩ := h.unit_data
  exact ⟨H 0 0,fun i u hu x hx => mem_closedBall_zero_iff.mpr ((b i).value hu hx)⟩

theorem FamilyJets.post [FiniteDimensional ℝ E] {K : Set E} {φ : E → F}
    (h : FamilyJets S (fun _ => 1) U) (op : IsOpen S)
    (cp : IsCompact K) (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w)
    (mem : ∀ i u, u ∈ S → ∀ x ∈ ball (0:C2) (1/4), U i u x ∈ K) :
    FamilyJets S (fun _ => 1) (fun i a => φ ∘ U i a) := by
  obtain ⟨H,b⟩ := h.unit_data
  obtain ⟨B,d⟩ := chart_post cp sm H
  exact family_unit fun i => d op (b i) (mem i)

theorem FamilyJets.smooth [FiniteDimensional ℝ E] {φ : E → F}
    (h : FamilyJets S (fun _ => 1) U) (op : IsOpen S) (sm : ContDiff ℝ ∞ φ) :
    FamilyJets S (fun _ => 1) (fun i a => φ ∘ U i a) := by
  obtain ⟨L,m⟩ := h.bounded
  exact h.post op (isCompact_closedBall _ L) (fun _ _ => sm.contDiffAt) m

theorem FamilyJets.gap [FiniteDimensional ℝ E] {K : Set E} {φ : E → F}
    (h : FamilyJets S (fun _ => 1) U) (b : FamilyJets S (fun _ => 1) V)
    (d : FamilyJets S δ (fun i => U i - V i)) (op : IsOpen S) (dp : ∀ i, 0 < δ i)
    (cp : IsCompact K) (sm : ∀ w ∈ K, ContDiffAt ℝ ∞ φ w)
    (mem : ∀ i u, u ∈ S → ∀ x ∈ ball (0:C2) (1/4), U i u x ∈ K ∧ V i u x ∈ K) :
    FamilyJets S δ (fun i a => φ ∘ U i a - φ ∘ V i a) := by
  obtain ⟨H,hd⟩ := h.unit_data
  obtain ⟨B,bd⟩ := b.unit_data
  obtain ⟨J,jd⟩ := d
  obtain ⟨L,est⟩ := chart_gap cp sm (fun k n => max (H k n) (B k n)) J
  exact ⟨L,fun i => est op (dp i) ((hd i).mono fun _ _ => le_max_left _ _)
    ((bd i).mono fun _ _ => le_max_right _ _) (jd i) (mem i)⟩

theorem FamilyJets.mixed (h : FamilyJets S δ U) (op : IsOpen S) (cv : Convex ℝ S)
    (dp : ∀ i, 0 < δ i)
    (sm : ∀ i a, a ∈ S → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (uncurry (U i)) (a,x))
    (n k : ℕ) {r : ℝ} (hr : r ≤ 1/4) :
    MixedInteriorBounds (fun _ => S) δ U n k r := by
  obtain ⟨_,b⟩ := (h.normalize op dp).unit_data
  exact chart_mixed_of_normalized op cv dp sm b n k hr

end Ricci5.Kummer.Forms.IndependentMarking
