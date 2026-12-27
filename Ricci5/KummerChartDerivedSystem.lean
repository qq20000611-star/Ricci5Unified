import Ricci5.KummerChartDifferentiate

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The differentiated weak system has the very same matrix, open set
and elliptic estimate. Its extra source contains no second derivative of w. -/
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


def SupportedJet (w : ChartVector) (D : JetIndex → C2 → ℝ) : Prop :=
  ∀ d : JetIndex, ChartWeakDerivative (w d.2) (tangentBasis d.1) (D d) ∧
    tsupport (D d) ⊆ tsupport (w d.2)

theorem chartOrder_jet {w : ChartVector} {n : ℕ} (h : ∀ j, ChartOrder (n+1) (w j)) :
    ∃ D : JetIndex → C2 → ℝ, SupportedJet w D := by
  have ex (d : JetIndex) : ∃ g, ChartWeakDerivative (w d.2) (tangentBasis d.1) g ∧
      tsupport g ⊆ tsupport (w d.2) := by
    have e := h d.2
    rw [ChartOrder] at e
    obtain ⟨_,du,_⟩ := e.2 d.1
    exact du.support_rep
  choose D hD using ex
  exact ⟨D,hD⟩

theorem CompactMatrixSystem.test_integral {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {u : ChartVector} (hu : ∀ j, MemLp (u j) 2 windowHaar) (k : Fin 4)
    {φ : C2 → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (matrixTest A u φ k) windowHaar ∧
    (∫ x, matrixTest A u φ k x ∂windowHaar) =
      ∑ d : JetIndex, ∫ x, A x k d * (jetKernelDir φ (tangentBasis d.1) x * u d.2 x)
        ∂windowHaar := by
  let T (d : JetIndex) (x : C2) := A x k d * (jetKernelDir φ (tangentBasis d.1) x * u d.2 x)
  have it (d : JetIndex) (_ : d ∈ Finset.univ) : Integrable (T d) windowHaar := by
    have ma := (h.smooth_entry k d).continuous.memLp_top_of_hasCompactSupport
      (h.compact_entry k d) windowHaar
    have md : MemLp (fun x => A x k d * jetKernelDir φ (tangentBasis d.1) x) 2 windowHaar :=
      ma.mul (chartDir_L2 hs hc _)
    simp only [T,←mul_assoc]
    exact md.integrable_mul (hu d.2)
  exact ⟨integrable_finsetSum _ it,integral_finsetSum _ it⟩

theorem CompactMatrixSystem.derived_weak {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {D E : JetIndex → C2 → ℝ} (hd : SupportedJet w D) (he : SupportedJet q E) (i : Fin 4) :
    MatrixWeakOn A (jetSlice D i) (differentiatedSource A w D E i) univ := by
  have md (j) : MemLp (jetSlice D i j) 2 windowHaar := (hd (i,j)).1.1
  refine ⟨fun j _ _ _ => (md j).restrict _,?_⟩
  intro k φ hs hc _
  obtain ⟨it,et⟩ := h.test_integral md k hs hc
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  let ψ := jetKernelDir φ (tangentBasis i)
  have sp := chartDir_smooth hs (tangentBasis i)
  have cp : HasCompactSupport ψ := hc.fderiv_apply ℝ _
  have orig := (h.weak.2 k ψ sp cp (subset_univ _)).2.2
  have old := (h.test_integral (fun j => (h.unknown j).1) k sp cp).2
  have de := (he (i,k)).1.2 φ hs hc
  have rev : (fun x => ψ x * q k x) =
      fun x => q k x * fderiv ℝ φ x (tangentBasis i) := funext fun _ => mul_comm _ _
  rw [old,rev,de] at orig
  let T (d : JetIndex) := chartProductDir (jetKernelDir (fun y => A y k d) (tangentBasis i))
    (w d.2) (D d) (tangentBasis d.1)
  have mt (d : JetIndex) : MemLp (T d) 2 windowHaar :=
    ((hd d).1.mul_smooth (h.unknown d.2).1 (chartDir_smooth (h.smooth_entry k d) (tangentBasis i))
      ((h.compact_entry k d).fderiv_apply ℝ _)).1
  have ig (d : JetIndex) (_ : d ∈ Finset.univ) :
      Integrable (fun x => φ x * T d x) windowHaar := mp.integrable_mul (mt d)
  have ie : Integrable (fun x => E (i,k) x * φ x) windowHaar := (he (i,k)).1.1.integrable_mul mp
  have rhs : (fun x => φ x * differentiatedSource A w D E i k x) =
      fun x => E (i,k) x * φ x + ∑ d, φ x * T d x := by
    funext x
    simp only [differentiatedSource,Pi.add_apply,chartStrongRow,mul_add,Finset.mul_sum,
      mul_comm (φ x) (E (i,k) x)]
    rfl
  rw [rhs]
  refine ⟨it,ie.add (integrable_finsetSum _ ig),?_⟩
  rw [et,integral_add ie (integrable_finsetSum _ ig),integral_finsetSum _ ig,
    ←neg_neg (∫ x, E (i,k) x * φ x ∂windowHaar),←orig,
    ←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact chartDir_commuted_pair (h.smooth_entry k d) (h.compact_entry k d)
    (h.unknown d.2).1 (hd (i,d.2)).1 (hd d).1 hs hc

theorem CompactMatrixSystem.derived_system {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {D E : JetIndex → C2 → ℝ} (hd : SupportedJet w D) (he : SupportedJet q E) (i : Fin 4) :
    CompactMatrixSystem A (jetSlice D i) (differentiatedSource A w D E i) V K := by
  refine ⟨h.op,h.positive,h.smooth,h.compact,?_,?_,h.estimate,h.derived_weak hd he i⟩
  · intro j
    have sub : tsupport (jetSlice D i j) ⊆ tsupport (w j) := (hd (i,j)).2
    exact ⟨(hd (i,j)).1.1,(h.unknown j).2.1.isCompact.of_isClosed_subset
      (isClosed_tsupport _) sub,sub.trans (h.unknown j).2.2⟩
  intro k
  let S := tsupport (q k) ∪ ⋃ j, tsupport (w j)
  have cs : IsCompact S := (h.source k).2.1.isCompact.union
    (isCompact_iUnion fun j => (h.unknown j).2.1.isCompact)
  have sv : S ⊆ V := union_subset (h.source k).2.2 (iUnion_subset fun j => (h.unknown j).2.2)
  have sub : tsupport (differentiatedSource A w D E i k) ⊆ S := by
    apply closure_minimal _ cs.isClosed
    intro x hx
    by_contra no
    have off (j) : x ∉ tsupport (w j) := fun z => no (Or.inr (mem_iUnion.mpr ⟨j,z⟩))
    have ez : x ∉ tsupport (E (i,k)) := fun z => no (Or.inl ((he (i,k)).2 z))
    have dz (d) : x ∉ tsupport (D d) := fun z => off d.2 ((hd d).2 z)
    apply hx
    simp [differentiatedSource,chartStrongRow,chartProductDir,
      image_eq_zero_of_notMem_tsupport ez,fun d => image_eq_zero_of_notMem_tsupport (dz d),
      fun j => image_eq_zero_of_notMem_tsupport (off j)]
  have mc := h.correction_order (n:=0) (D:=D) (fun j => (h.unknown j).1)
    (fun d => (hd d).1.1) i k
  exact ⟨(he (i,k)).1.1.add mc.mem,cs.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans sv⟩

end Ricci5.Kummer.Forms.IndependentMarking
