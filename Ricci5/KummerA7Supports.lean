import Ricci5.KummerA7Dyadic

/-! # Essential bounds on measurable supports imply summable budgets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A V : ℝ}

structure Supported (μ : Measure X) (f : X → ℝ) (A V : ℝ) : Prop where
  measurable : AEStronglyMeasurable f μ
  range : ∀ᵐ y ∂μ, 0 ≤ f y ∧ f y ≤ A
  small : ∃ S, MeasurableSet S ∧ μ S ≠ ∞ ∧ μ.real S ≤ V ∧ ∀ᵐ y ∂μ, y ∉ S → f y = 0

theorem Supported.budget (h : Supported μ f A V) (a : 0 ≤ A) : Budget μ f A (A*V) := by
  obtain ⟨S,s,m,w,j⟩ := h.small
  have k := (integrable_indicator_iff s).mpr (integrableOn_const (C:=A) m)
  have l : ∀ᵐ y ∂μ, f y ≤ S.indicator (fun _ => A) y := by
    filter_upwards [h.range,j] with y i v
    by_cases p : y ∈ S
    · simpa [p] using i.2
    simp [p,v p]
  have i := k.mono' h.measurable ((h.range.and l).mono fun y x =>
    (Real.norm_of_nonneg x.1.1).le.trans x.2)
  refine ⟨i,h.range,(integral_mono_ae i k l).trans ?_⟩
  rw [integral_indicator s,setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left w a

variable {T D ν : ℝ} {m : ℕ} {v : ℝ → Measure X} {r : ℝ → X → ℝ}
    {F : Index → ℝ → X → ℝ}

structure Dyadic (T : ℝ) (v : ℝ → Measure X) (r : ℝ → X → ℝ)
    (F : Index → ℝ → X → ℝ) (D ν : ℝ) (m : ℕ) : Prop where
  bounded : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
    AEStronglyMeasurable (F (.inl ()) s) (v s) ∧
    ∀ᵐ y ∂v s, 0 ≤ F (.inl ()) s y ∧ F (.inl ()) s y ≤ D
  central : ∀ i, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
    Supported (v s) (F (.inr (.inl i)) s) (height D ν i) (supportBound D (2*m+1/2) i)
  outer : ∀ i, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
    Supported (v s) (F (.inr (.inr i)) s) (height D ν i) (supportBound D (4*m+1) i)
  cover : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Covers (v s) (fun y => r s y ^ 2) (fun i => F i s)

theorem Dyadic.envelopes (h : Dyadic T v r F D ν m) (d : 0 ≤ D) (u : 0 ≤ V)
    (l : ∀ s ∈ Ioo 0 T, IsFiniteMeasure (v s))
    (w : ∀ s ∈ Ioo 0 T, (v s).real univ ≤ V) :
    Envelopes T v (fun s y => r s y ^ 2) F (size D ν)
      (fun i => size D ν i * vol D V m i) := by
  refine ⟨size_nn d ν,fun i => mul_nonneg (size_nn d ν i) (vol_nn d u m i),?_,h.cover⟩
  intro i
  suffices ∀ᵐ s ∂volume.restrict (Ioo 0 T), Supported (v s) (F i s)
      (size D ν i) (vol D V m i) from this.mono fun _ y => y.budget (size_nn d ν i)
  rcases i with _|i|i
  · filter_upwards [h.bounded,ae_restrict_mem measurableSet_Ioo] with s p q
    let := l s q
    exact ⟨p.1,p.2,univ,MeasurableSet.univ,measure_ne_top _ _,w s q,
      Eventually.of_forall fun x z => (z (mem_univ x)).elim⟩
  · exact h.central i
  · exact h.outer i

end Ricci5.A7
