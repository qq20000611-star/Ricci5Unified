import Ricci5.KummerFirstOrderDilation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniform bounds for an actual family of smooth approximations. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure

open scoped Pointwise

theorem kernel_eventually_inside {κ f : C2 → ℝ} (hc : HasCompactSupport κ)
    (hf : HasCompactSupport f) {V : Set C2} (ho : IsOpen V) (inc : tsupport f ⊆ V) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), tsupport (chartMollify f (chartDilate κ t)) ⊆ V := by
  let F : ℝ × (C2 × C2) → C2 := fun a => a.2.1 + a.1 • a.2.2
  have cf : Continuous F := by unfold F; fun_prop
  have sub : ({0} : Set ℝ) ×ˢ (tsupport f ×ˢ tsupport κ) ⊆ F ⁻¹' V := by
    rintro ⟨t,y,z⟩ ⟨ht,hy,_⟩
    change t = 0 at ht
    simpa [F,ht] using inc hy
  obtain ⟨u,v,hu,_,hi,hj,hv⟩ := generalized_tube_lemma isCompact_singleton
    (hf.isCompact.prod hc.isCompact) (ho.preimage cf) sub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hi (mem_singleton 0))),
    self_mem_nhdsWithin] with t htu ht
  let S := (fun z : C2 => t • z) '' tsupport κ
  have cs : IsCompact S := hc.isCompact.image (by fun_prop)
  have sub' : tsupport (chartMollify f (chartDilate κ t)) ⊆ tsupport f + S := by
    apply closure_minimal _ (hf.isCompact.add cs).isClosed
    apply (support_convolution_subset (lsmul ℝ ℝ)).trans
    exact add_subset_add subset_closure (subset_closure.trans (chartDilate_support hc ht))
  apply sub'.trans
  rintro _ ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩
  exact hv (show (t,y,z) ∈ u ×ˢ v from ⟨htu,hj ⟨hy,hz⟩⟩)

theorem CompactMatrixSystem.dilated_test {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {κ : C2 → ℝ} (hk : ChartKernel κ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), LocalJetTest (mollifiedVector w (chartDilate κ t)) V := by
  have ins : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, tsupport (chartMollify (w j) (chartDilate κ t)) ⊆ V :=
    eventually_all.mpr fun j => kernel_eventually_inside hk.compact
      (h.unknown j).2.1 h.op (h.unknown j).2.2
  filter_upwards [ins,self_mem_nhdsWithin] with t hi ht
  have kt := hk.dilate (show 0 < t from ht)
  exact ⟨fun j => kt.compact.contDiff_convolution_right (lsmul ℝ ℝ)
      ((h.unknown j).1.locallyIntegrable (by norm_num)) kt.smooth,
    fun j => (h.unknown j).2.1.convolution (lsmul ℝ ℝ) kt.compact,hi⟩

theorem CompactMatrixSystem.dilated_energy {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {κ : C2 → ℝ} (hk : ChartKernel κ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ x, realEnergy (firstJetAt (mollifiedVector w (chartDilate κ t)) x) ∂windowHaar) ≤ L := by
  let m := ∫ z, jetKernelCost κ z ∂windowHaar
  obtain ⟨L,hl,bd⟩ := h.uniform_energy (lt_of_lt_of_le zero_lt_one (le_max_right m 1))
  refine ⟨L,hl,?_⟩
  filter_upwards [h.dilated_test hk,self_mem_nhdsWithin] with t test ht
  have kt := hk.dilate (show 0 < t from ht)
  exact bd _ kt.smooth kt.compact ((chartDilate_cost hk.smooth ht).trans_le (le_max_left _ _)) test

end Ricci5.Kummer.Forms.IndependentMarking
