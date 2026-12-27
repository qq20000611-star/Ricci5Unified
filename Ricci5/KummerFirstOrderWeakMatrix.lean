import Ricci5.KummerFirstOrderEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Identify the divergence system and the weak one-form equation on the same
neighborhood. The test source is the negative of the divergence. -/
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

def chartComponents (a : RealCovector) (i : ChartIndex) : ChartVector :=
  fun j x => covChart a i x (tangentBasis j)

def matrixTest (A : C2 → SystemMatrix) (v : ChartVector) (φ : C2 → ℝ) (k : Fin 4) (x : C2) :=
  jetAction (A x) (pureJet (fun j => fderiv ℝ φ x (tangentBasis j)) (valueAt v x)) k

def MatrixWeakOn (A : C2 → SystemMatrix) (v q : ChartVector) (U : Set C2) : Prop :=
  (∀ j K, IsCompact K → K ⊆ U → MemLp (v j) 2 (windowHaar.restrict K)) ∧
  ∀ (k : Fin 4) (φ : C2 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    Integrable (matrixTest A v φ k) windowHaar ∧
    Integrable (fun x => φ x * q k x) windowHaar ∧
    (∫ x, matrixTest A v φ k x ∂windowHaar) = ∫ x, φ x * q k x ∂windowHaar

def chartTestSource (M : IndependentMarking) (f : Resolved → ℝ) (u : Resolved → Period)
    (c : ℝ) (v : Period) (i : ChartIndex) [Nonempty i.domain] : ChartVector :=
  Fin.cases (fun x => (f (i.chart.symm x) - c) * M.volumeFactor (i.chart.symm x))
    (fun k x => -(u - M.basisTerm v) (i.chart.symm x) k)

theorem matrixTest_components (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (a : RealCovector) (φ : C2 → ℝ) (k : Fin 4) (x : C2) :
    matrixTest (M.firstOrderMatrix g H i) (chartComponents a i) φ k x =
      M.rowJetPair g H i x k (fderiv ℝ φ x) (covChart a i x) := by
  unfold matrixTest
  rw [matrix_pure,jetCovector_reconstruct]
  change M.rowJetPair g H i x k _ (jetCovector (fun j => covChart a i x (tangentBasis j))) = _
  rw [jetCovector_reconstruct]

theorem matrixTest_off (A : C2 → SystemMatrix) (v : ChartVector) {φ : C2 → ℝ}
    (k : Fin 4) {x : C2} (hx : x ∉ tsupport φ) : matrixTest A v φ k x = 0 := by
  simp [matrixTest,jetAction,pureJet,fderiv_of_notMem_tsupport ℝ hx]

theorem chart_to_matrix_row {M : IndependentMarking} {i : ChartIndex} [Nonempty i.domain]
    {q : Resolved → ℝ} {B : C2 → ChartDual → ℝ} (w : M.ChartWeakIdentity i q B)
    {A : C2 → SystemMatrix} {v : ChartVector} {k : Fin 4} {U : Set C2}
    (sub : U ⊆ M.chartPatch i) (zero : ∀ x, B x 0 = 0)
    (eq : ∀ x ∈ U, ∀ φ, matrixTest A v φ k x = B x (fderiv ℝ φ x))
    {φ : C2 → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ U) :
    Integrable (matrixTest A v φ k) windowHaar ∧
    Integrable (fun x => φ x * q (i.chart.symm x)) windowHaar ∧
    (∫ x, matrixTest A v φ k x ∂windowHaar) = ∫ x, φ x * q (i.chart.symm x) ∂windowHaar := by
  obtain ⟨it,iq,e⟩ := w φ hs hc (ht.trans sub)
  have ef : (fun x => B x (fderiv ℝ φ x)) = matrixTest A v φ k := by
    funext x
    by_cases hx : x ∈ U
    · exact (eq x hx φ).symm
    have off : x ∉ tsupport φ := fun h => hx (ht h)
    rw [matrixTest_off _ _ _ off,fderiv_of_notMem_tsupport ℝ off,zero]
  rw [ef] at it e
  have out {x} (hx : x ∉ i.chart.target) : x ∉ tsupport φ := fun h => hx (sub (ht h)).1
  have ot (x) (hx : x ∉ i.chart.target) := matrixTest_off A v k (out hx)
  have oq (x) (hx : x ∉ i.chart.target) : φ x * q (i.chart.symm x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (out hx),zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ot,
    setIntegral_eq_integral_of_forall_compl_eq_zero oq] at e
  exact ⟨it.integrable_of_forall_notMem_eq_zero ot,iq.integrable_of_forall_notMem_eq_zero oq,e⟩

theorem chart_to_matrix (M : IndependentMarking) {g : GaugeMetric} {a : RealCovector}
    {f : Resolved → ℝ} {u : Resolved → Period} {c : ℝ} {v : Period}
    (w : M.ChartSystem g a f u c v) {y : Resolved} (F : SurfaceFrame y) [Nonempty F.index.domain]
    (H : GaugeFrame) {U : Set C2} (sub : U ⊆ M.chartPatch F.index)
    (coeff : ∀ x ∈ U, ∀ ξ b, M.fluxMatrixRow g H F.index x ξ (covChart b F.index x) =
      chartFluxPair (M.dualFlux g b) F.index x ξ) :
    MatrixWeakOn (M.firstOrderMatrix g H F.index) (chartComponents a F.index)
      (M.chartTestSource f u c v F.index) U := by
  constructor
  · intro j K hk hi
    exact (w.1 F.index K hk (fun _ hx => (sub (hi hx)).1)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ (tangentBasis j))
  · intro k φ hs hc ht
    cases k using Fin.cases with
    | zero =>
      apply chart_to_matrix_row (w.2 F).1 sub (fun x => by simp [chartFluxPair]) _ hs hc ht
      intro x hx ψ
      rw [matrixTest_components,rowJetPair_zero,coeff x hx]
    | succ k =>
      apply chart_to_matrix_row ((w.2 F).2 k) sub (fun x => by simp [chartWedgePair]) _ hs hc ht
      intro x hx ψ
      rw [matrixTest_components,rowJetPair_succ]
      rfl

end Ricci5.Kummer.Forms.IndependentMarking
