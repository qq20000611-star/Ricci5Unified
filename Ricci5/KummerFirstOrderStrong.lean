import Ricci5.KummerFirstOrderProduct

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A strong L² equation. Both parts of the divergence are retained, and
the derivative representatives are supported in the original compact set. -/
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


def chartStrongRow (A : C2 → SystemMatrix) (w : ChartVector) (D : JetIndex → C2 → ℝ)
    (k : Fin 4) (x : C2) :=
  ∑ d : JetIndex, chartProductDir (fun z => A z k d) (w d.2) (D d) (tangentBasis d.1) x

theorem chartStrongRow_split (A : C2 → SystemMatrix) (w : ChartVector)
    (D : JetIndex → C2 → ℝ) (k : Fin 4) (x : C2) :
    chartStrongRow A w D k x = jetAction (A x) (fun d => D d x) k +
      lowerJet (jetCoefficientDerivative A x) (valueAt w x) k := by
  simp only [chartStrongRow,chartProductDir,Finset.sum_add_distrib]
  rfl

theorem CompactMatrixSystem.compact_entry {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) (k : Fin 4) (d : JetIndex) :
    HasCompactSupport (fun x => A x k d) := by
  apply HasCompactSupport.intro h.compact.isCompact
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem CompactMatrixSystem.strong_row {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {D : JetIndex → C2 → ℝ}
    (hd : ∀ d : JetIndex, ChartWeakDerivative (w d.2) (tangentBasis d.1) (D d)) (k : Fin 4) :
    MemLp (chartStrongRow A w D k) 2 windowHaar ∧
    ∀ᵐ x ∂windowHaar, chartStrongRow A w D k x = -q k x := by
  let a (d : JetIndex) (x : C2) := A x k d
  let G (d : JetIndex) := chartProductDir (a d) (w d.2) (D d) (tangentBasis d.1)
  have rule (d : JetIndex) : ChartWeakDerivative (a d * w d.2) (tangentBasis d.1) (G d) :=
    (hd d).mul_smooth (h.unknown d.2).1 (h.smooth_entry k d) (h.compact_entry k d)
  have mr : MemLp (chartStrongRow A w D k) 2 windowHaar :=
    memLp_finsetSum (f:=G) Finset.univ (fun d _ => (rule d).1)
  refine ⟨mr,?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq (mr.locallyIntegrable (by norm_num))
    ((h.source k).1.neg.locallyIntegrable (by norm_num))
  intro φ hs hc
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  let T (d : JetIndex) (x : C2) := (a d * w d.2) x * fderiv ℝ φ x (tangentBasis d.1)
  have it (d : JetIndex) : Integrable (T d) windowHaar := by
    have ma := (h.smooth_entry k d).continuous.memLp_top_of_hasCompactSupport
      (h.compact_entry k d) windowHaar
    have mw : MemLp (a d * w d.2) 2 windowHaar := ma.mul (h.unknown d.2).1
    exact mw.integrable_mul (chartDir_L2 hs hc _)
  have ig (d : JetIndex) : Integrable (fun x => G d x * φ x) windowHaar :=
    (rule d).1.integrable_mul mp
  have et : matrixTest A w φ k = fun x => ∑ d, T d x := by
    funext x
    unfold matrixTest jetAction
    apply Finset.sum_congr rfl
    intro d _
    simp only [T,a,Pi.mul_apply,pureJet,valueAt]
    ring
  have eq := (h.weak.2 k φ hs hc (subset_univ _)).2.2
  rw [et,integral_finsetSum _ (fun d _ => it d)] at eq
  have e : (fun x => φ x • chartStrongRow A w D k x) = fun x => ∑ d, G d x * φ x := by
    funext x
    rw [smul_eq_mul,mul_comm,chartStrongRow,Finset.sum_mul]
  rw [e,integral_finsetSum _ (fun d _ => ig d)]
  simp only [smul_eq_mul,Pi.neg_apply,mul_neg,integral_neg,←eq,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact neg_eq_iff_eq_neg.mp ((rule d).2 φ hs hc).symm

theorem CompactMatrixSystem.strong_jet {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) :
    ∃ D : JetIndex → C2 → ℝ,
      (∀ d : JetIndex, ChartWeakDerivative (w d.2) (tangentBasis d.1) (D d) ∧
        tsupport (D d) ⊆ tsupport (w d.2)) ∧
      (∀ k, MemLp (chartStrongRow A w D k) 2 windowHaar) ∧
      ∀ᵐ x ∂windowHaar, ∀ k, chartStrongRow A w D k x = -q k x := by
  obtain ⟨D,C,_,hd⟩ := h.weak_jet
  choose E he using fun d => (hd d).1.support_rep
  have eq := h.strong_row (D:=E) fun d => (he d).1
  exact ⟨E,he,fun k => (eq k).1,eventually_all.mpr fun k => (eq k).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
