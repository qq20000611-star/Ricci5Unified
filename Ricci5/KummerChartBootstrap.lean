import Ricci5.KummerChartDerivedSystem

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The compactly supported first-order elliptic system gains one full
Sobolev order for every nonnegative integer order of its source. -/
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


theorem CompactMatrixSystem.gain_order {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    (n : ℕ) (src : ∀ k, ChartOrder n (q k)) : ∀ j, ChartOrder (n+1) (w j) := by
  induction n generalizing w q with
  | zero =>
    obtain ⟨D,_,_,hd⟩ := h.weak_jet
    intro j
    rw [ChartOrder]
    exact ⟨(h.unknown j).1,fun i => ⟨D (i,j),(hd (i,j)).1,(hd (i,j)).1.1⟩⟩
  | succ n ih =>
    have hw := ih h (fun k => (src k).previous)
    obtain ⟨D,hd⟩ := chartOrder_jet hw
    obtain ⟨E,he⟩ := chartOrder_jet src
    have ord (d : JetIndex) : ChartOrder n (D d) :=
      (hw d.2).derivative (hd d).1
    have next (i k : Fin 4) : ChartOrder n (differentiatedSource A w D E i k) :=
      ((src k).derivative (he (i,k)).1).add
        (h.correction_order (fun j => (hw j).previous) ord i k)
    intro j
    rw [ChartOrder]
    refine ⟨hw j,?_⟩
    intro i
    exact ⟨D (i,j),(hd (i,j)).1,ih (h.derived_system hd he i) (next i) j⟩

theorem chartOrder_negative_test {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {χ : C2 → ℝ} (hs : ContDiff ℝ ∞ χ) {n : ℕ} (hw : ∀ j, ChartOrder n (w j)) (k : Fin 4) :
    ChartOrder n (fun x => -matrixTest A w χ k x) := by
  let b (d : JetIndex) := (fun y => -(A y k d)) * jetKernelDir χ (tangentBasis d.1)
  have eq : (fun x => -matrixTest A w χ k x) = fun x => ∑ d, (b d * w d.2) x := by
    funext x
    unfold matrixTest jetAction
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [b,pureJet,valueAt,jetKernelDir,Pi.mul_apply]
    ring
  rw [eq]
  apply chartOrder_sum (f:=fun d => b d * w d.2)
  intro d
  have ca : HasCompactSupport (fun y => -(A y k d)) := (h.compact_entry k d).neg
  exact (hw d.2).mul_smooth ((h.smooth_entry k d).neg.mul (chartDir_smooth hs _)) ca.mul_right

theorem CompactMatrixSystem.recut {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {χ : C2 → ℝ} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    CompactMatrixSystem A (cutVector χ w) (cutTestSource A χ w q) V K := by
  have mw (j) : MemLp (cutVector χ w j) 2 windowHaar :=
    (hs.continuous.memLp_top_of_hasCompactSupport hc windowHaar).mul (h.unknown j).1
  have mt (k) : MemLp (matrixTest A w χ k) 2 windowHaar := by
    have e := chartOrder_negative_test h hs (n:=0) (fun j => (h.unknown j).1) k
    simpa only [Pi.neg_def,neg_neg] using e.mem.neg
  refine ⟨h.op,h.positive,h.smooth,h.compact,?_,?_,h.estimate,?_⟩
  · intro j
    have sub : tsupport (cutVector χ w j) ⊆ tsupport (w j) :=
      tsupport_mul_subset_right (f:=χ)
    exact ⟨mw j,(h.unknown j).2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) sub,
      sub.trans (h.unknown j).2.2⟩
  · intro k
    have mq : MemLp (fun x => χ x * q k x) 2 windowHaar :=
      (hs.continuous.memLp_top_of_hasCompactSupport hc windowHaar).mul (h.source k).1
    let S := tsupport (q k) ∪ ⋃ j, tsupport (w j)
    have cs : IsCompact S := (h.source k).2.1.isCompact.union
      (isCompact_iUnion fun j => (h.unknown j).2.1.isCompact)
    have sv : S ⊆ V := union_subset (h.source k).2.2 (iUnion_subset fun j => (h.unknown j).2.2)
    have sub : tsupport (cutTestSource A χ w q k) ⊆ S := by
      apply closure_minimal _ cs.isClosed
      intro x hx
      by_contra no
      have off (j) : x ∉ tsupport (w j) := fun z => no (Or.inr (mem_iUnion.mpr ⟨j,z⟩))
      have ez : x ∉ tsupport (q k) := fun z => no (Or.inl z)
      apply hx
      simp [cutTestSource,matrixTest,jetAction,pureJet,valueAt,
        image_eq_zero_of_notMem_tsupport ez,fun j => image_eq_zero_of_notMem_tsupport (off j)]
    exact ⟨mq.sub (mt k),cs.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans sv⟩
  refine ⟨fun j _ _ _ => (mw j).restrict _,?_⟩
  intro k φ hp cp _
  obtain ⟨it,ir,eq⟩ := h.weak.2 k (χ*φ) (hs.mul hp) hc.mul_right (subset_univ _)
  let B := fun x => φ x * matrixTest A w χ k x
  have ib : Integrable B windowHaar := by
    have ip : MemLp φ 2 windowHaar := hp.continuous.memLp_of_hasCompactSupport cp
    exact ip.integrable_mul (mt k)
  have e : matrixTest A (cutVector χ w) φ k = matrixTest A w (χ*φ) k - B := by
    funext x
    simp only [Pi.sub_apply,matrixTest_mul A w hs hp,B,add_sub_cancel_right]
  have f : (fun x => φ x * cutTestSource A χ w q k x) = (fun x => (χ*φ) x * q k x) - B := by
    funext x
    simp only [cutTestSource,Pi.sub_apply,Pi.mul_apply,B]
    ring
  rw [e,f]
  exact ⟨it.sub ib,ir.sub ib,by rw [integral_sub' it ib,integral_sub' ir ib,eq]⟩

end Ricci5.Kummer.Forms.IndependentMarking
