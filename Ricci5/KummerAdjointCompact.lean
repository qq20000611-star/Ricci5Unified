import Ricci5.KummerFiniteRowRange

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A compactness lemma for a family of quadratic tests. A single coefficient
of the signed null Lagrangian is essential when integrating the estimate. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

abbrev Probe := {g : Resolved → ℝ // ScalarSmoothOnK3 g}
abbrev ProbeBound := ℕ × Finset Probe

def probeWeight (b : ProbeBound) : ℝ := (b.1 : ℝ) + 1

theorem probeWeight_pos (b : ProbeBound) : 0 < probeWeight b := by
  unfold probeWeight
  positivity

def ProbeEstimate (b : ProbeBound) (W D : ℝ) (P : Probe → ℝ) : Prop :=
  W / probeWeight b < D + probeWeight b * ∑ j ∈ b.2, (P j)^2

theorem ProbeEstimate.mono {a b : ProbeBound} {W D : ℝ} {P : Probe → ℝ}
    (he : ProbeEstimate a W D P) (hw : 0 ≤ W) (h : a ≤ b) : ProbeEstimate b W D P := by
  have hn : probeWeight a ≤ probeWeight b :=
    add_le_add (Nat.cast_le.mpr h.1) le_rfl
  have hs : (∑ j ∈ a.2, (P j)^2) ≤ ∑ j ∈ b.2, (P j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h.2 (fun _ _ _ => sq_nonneg _)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left hw (probeWeight_pos a) hn)
    (lt_of_lt_of_le he (add_le_add le_rfl (mul_le_mul hn hs
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (probeWeight_pos b).le)))

theorem probe_exists (W D : ℝ) (P : Probe → ℝ) (hw : 0 ≤ W)
    (pos : (∀ j, P j = 0) → 0 < D) : ∃ b, ProbeEstimate b W D P := by
  classical
  by_cases h : ∀ j, P j = 0
  · obtain ⟨n,hn⟩ := exists_nat_gt (W / D)
    refine ⟨(n,∅),?_⟩
    simp only [ProbeEstimate,Finset.sum_empty,mul_zero,add_zero]
    apply (div_lt_iff₀ (probeWeight_pos _)).mpr
    have hh := (div_lt_iff₀ (pos h)).mp hn
    change W < D * ((n:ℝ)+1)
    nlinarith [pos h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hp : 0 < (P j)^2 := sq_pos_of_ne_zero hj
  obtain ⟨n,hn⟩ := exists_nat_gt ((W-D)/(P j)^2)
  refine ⟨(n,{j}),?_⟩
  simp only [ProbeEstimate,probeWeight,Finset.sum_singleton]
  have hn' := (div_lt_iff₀ hp).mp hn
  exact lt_of_le_of_lt (div_le_self hw (by simp)) (by nlinarith)

theorem probe_cover {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hc : IsCompact K)
    (s : ProbeBound → Set Y) (mono : Monotone s)
    (localBound : ∀ y ∈ K, ∃ b, s b ∈ 𝓝 y) :
    ∃ b, K ⊆ interior (s b) := by
  classical
  apply hc.elim_directed_cover (fun b => interior (s b)) (fun _ => isOpen_interior)
  · intro y hy
    obtain ⟨b,hb⟩ := localBound y hy
    exact mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  · exact fun a b => ⟨a ⊔ b,interior_mono (mono le_sup_left),interior_mono (mono le_sup_right)⟩

abbrev RowJet := Fin 3 → ChartDual

theorem probe_sum_cont {ι Y : Type*} [TopologicalSpace Y] {z : Y} (s : Finset ι)
    {f : ι → Y → ℝ} (h : ∀ j, ContinuousAt (f j) z) :
    ContinuousAt (fun w => ∑ j ∈ s, f j w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem local_probes (W D : C2 × RowJet → ℝ) (P : Probe → C2 × RowJet → ℝ) (p : C2)
    (hw : ∀ z, 0 ≤ W z)
    (cw : ∀ x, ContinuousAt W (p,x)) (cd : ∀ x, ContinuousAt D (p,x))
    (cp : ∀ j x, ContinuousAt (P j) (p,x))
    (pos : ∀ x : RowJet, x ≠ 0 → (∀ j, P j (p,x) = 0) → 0 < D (p,x)) :
    ∃ b, ∀ᶠ q in 𝓝 p, ∀ x : RowJet, ‖x‖ = 1 →
      ProbeEstimate b (W (q,x)) (D (q,x)) (fun j => P j (q,x)) := by
  let S := Metric.sphere (0:RowJet) 1
  let B (b : ProbeBound) := {z | ProbeEstimate b (W z) (D z) (fun j => P j z)}
  have mon : Monotone B := fun _ _ hab z hz => ProbeEstimate.mono hz (hw z) hab
  have comp : IsCompact S := isCompact_sphere _ _
  have loc : ∀ z ∈ ({p} : Set C2) ×ˢ S, ∃ b, B b ∈ 𝓝 z := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have eq : q = p := hq
    subst p
    have nx : x ≠ 0 := by
      rintro rfl
      simp [S] at hx
    obtain ⟨b,hb⟩ := probe_exists _ _ _ (hw (q,x)) (pos x nx)
    refine ⟨b,?_⟩
    have cs : ContinuousAt (fun z => ∑ j ∈ b.2, (P j z)^2) (q,x) :=
      probe_sum_cont _ (f:=fun j z => (P j z)^2) (fun j => (cp j x).pow 2)
    exact ((cw x).div_const (probeWeight b)).eventually_lt
      ((cd x).add (continuousAt_const.mul cs)) hb
  obtain ⟨b,hb⟩ := probe_cover (isCompact_singleton.prod comp) B mon loc
  obtain ⟨u,v,hu,_,pu,sv,uv⟩ := generalized_tube_lemma isCompact_singleton comp isOpen_interior hb
  refine ⟨b,?_⟩
  filter_upwards [hu.mem_nhds (pu (mem_singleton p))] with q hq
  intro x hx
  have xs : x ∈ S := by simpa [S,Metric.mem_sphere] using hx
  exact (show (q,x) ∈ B b from interior_subset (uv (show (q,x) ∈ u ×ˢ v from ⟨hq,sv xs⟩)))

end Ricci5.Kummer.Forms.IndependentMarking
