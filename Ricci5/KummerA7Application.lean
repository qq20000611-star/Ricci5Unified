import Ricci5.KummerA7Supports
import Ricci5.KummerA7Volume
import Ricci5.GlobalReduction

/-! # A7 on a compact smooth flow from the heat and entropy identities -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

open scoped Manifold ContDiff
variable {X : Type*} [MeasurableSpace X] {T a b S : ℝ} {μ : ℝ → Measure X}
    {R r : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ} {Q : HeatForm X}

def constant (T a S : ℝ) : ℝ :=
  let κ := max 0 (-a)
  heatUpperConstant T κ (entropyAllowance T κ S)

structure Estimates (T a b C : ℝ) (μ : ℝ → Measure X)
    (R r : ℝ → X → ℝ) (K : ℝ → ℝ → X → X → ℝ) : Prop where
  pos : 0 < C
  kernel : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x y, K s t x y ∈ Icc 0 (C*(t-s)^(-(5/2):ℝ))
  minimum : ∀ t ∈ Ico 0 T, ∀ x, a ≤ R t x
  envelopes : ∀ {ι : Type} [Countable ι] {F : ι → ℝ → X → ℝ} {A B : ι → ℝ},
    Envelopes T μ (fun s y => r s y ^ 2) F A B → (Summable fun j => price (A j) (B j)) →
    ∀ t ∈ Ico 0 T, ∀ x, R t x ≤ b + 10/3*C^(2/5 : ℝ) * ∑' j, price (A j) (B j)
  volume_le : ∀ t ∈ Ico 0 T, (μ t).real univ ≤ Real.exp ((max 0 (-a))*T) * (μ 0).real univ
  dyadic : ∀ {F : Index → ℝ → X → ℝ} {D ν : ℝ} {m : ℕ},
    0 ≤ D → 5 ≤ m → 4/5 < ν → Dyadic T μ r F D ν m →
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |R t x| ≤ M

theorem estimates (p : 0 < T) (c : 0 < S) (i : ∀ x, R 0 x ∈ Icc a b)
    (rep : HeatEvolutionData T μ R r K) (g : HeatKernelCalculus T μ R K Q)
    (sob : InitialSobolev S (μ 0) Q) (d : PerelmanTransport T μ R Q)
    (fin : ∀ t ∈ Ico 0 T, IsFiniteMeasure (μ t))
    (j : ∀ t ∈ Ioo 0 T, AEMeasurable (Function.uncurry (K 0 t)) ((μ t).prod (μ 0))) :
    Estimates T a b (constant T a S) μ R r K := by
  let κ := max 0 (-a)
  have κn : 0 ≤ κ := le_max_left _ _
  have κl : -κ ≤ a := neg_le.mp (le_max_right 0 (-a))
  have low (t) (v : t ∈ Ico 0 T) (x) := lower rep g i v x
  have l (t) (v : t ∈ Ico 0 T) (x) := κl.trans (low t v x)
  have e := uniformEntropy_of_transport c κn (fun x => κl.trans (i x).1) sob d
  have cp : 0 < constant T a S := heatUpperConstant_pos _ _ _
  have k {s t} (u : 0 ≤ s) (v : s < t) (w : t < T) (x y : X) :
      K s t x y ∈ Icc 0 (constant T a S*(t-s)^(-(5/2):ℝ)) :=
    ⟨kernel_nonneg g u v w x y,g.pointwise_upper e κn l rep.mass_one u v w x y⟩
  let V := Real.exp (κ*T)*(μ 0).real univ
  have w : ∀ t ∈ Ico 0 T, (μ t).real univ ≤ V := by
    intro t h
    let := fin 0 ⟨le_rfl,p⟩
    let := fin t h
    exact volume_bound g rep l κn h (fun hp => j t ⟨hp,h.2⟩)
  refine ⟨cp,k,low,fun h u _ v => upper rep i cp.le k h u v,w,?_⟩
  intro F D ν m z j' v h
  have s := h.envelopes z (show 0 ≤ V from mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (fun _ x => fin _ (Ioo_subset_Ico_self x)) (fun _ x => w _ (Ioo_subset_Ico_self x))
  refine ⟨max (-a) (b+10/3*constant T a S^(2/5:ℝ)*
    ∑' j, price (size D ν j) (size D ν j * vol D V m j)),?_⟩
  intro t o x
  exact abs_le.mpr ⟨(neg_le.mp (le_max_left (-a) _)).trans (low _ o x),
    le_max_of_le_right (upper rep i cp.le k s (dyadic_series z V j' v) o x)⟩

variable [TopologicalSpace X] [BorelSpace X] [Nonempty X] [CompactSpace X] [ChartedSpace Space5 X]
  [IsManifold 𝓘(ℝ, Space5) ∞ X]

/-- The extremal initial scalar values exist by compactness. No source
bound enters either the kernel estimate or the lower scalar bound. -/
theorem a7 (p : 0 < T) (g : ChartRicciFlow X T)
    (c : 0 < S) (rep : HeatEvolutionIdentities g μ K)
    (h : HeatKernelCalculus T μ g.scalar K Q) (sob : InitialSobolev S (μ 0) Q)
    (d : PerelmanTransport T μ g.scalar Q)
    (fin : ∀ t ∈ Ico 0 T, IsFiniteMeasure (μ t))
    (j : ∀ t ∈ Ioo 0 T, AEMeasurable (Function.uncurry (K 0 t)) ((μ t).prod (μ 0))) :
    let a := sInf (range (g.scalar 0))
    let b := sSup (range (g.scalar 0))
    a ∈ range (g.scalar 0) ∧ b ∈ range (g.scalar 0) ∧
    Estimates T a b (constant T a S) μ g.scalar g.ricciNorm K := by
  have k := isCompact_range (g.continuous_scalar_slice ⟨le_rfl,p⟩)
  refine ⟨k.sInf_mem (range_nonempty _),k.sSup_mem (range_nonempty _),
    estimates p c (fun x => ?_) (g.heatEvolutionData p rep) h sob d fin j⟩
  exact ⟨csInf_le k.bddBelow (mem_range_self _),le_csSup k.bddAbove (mem_range_self _)⟩

end Ricci5.A7
