import Ricci5.KummerFirstOrderEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The four real rows used in the weak identities, in the coordinate coframe. -/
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

def jetBasis (k : Fin 4) : ChartDual := (tangentBasis.coord k).toContinuousLinearMap

def jetCovector (v : GaugeVector) : ChartDual := ∑ i, v i • jetBasis i

theorem jetCovector_apply (v : GaugeVector) (k : Fin 4) :
    jetCovector v (tangentBasis k) = v k := by
  have a (i) : jetBasis i (tangentBasis k) = tangentBasis.repr (tangentBasis k) i := rfl
  simp [jetCovector,_root_.sum_apply,smul_apply,a,Finsupp.single_apply]

theorem jetCovector_nonzero {v : GaugeVector} (h : v ≠ 0) : jetCovector v ≠ 0 := by
  intro e
  apply h
  funext i
  rw [←jetCovector_apply v i,e]
  rfl

theorem jetCovector_reconstruct (a : ChartDual) :
    jetCovector (fun j => a (tangentBasis j)) = a := by
  apply ContinuousLinearMap.ext
  intro v
  have e := tangentBasis.sum_repr v
  rw [←e]
  simp only [map_sum,map_smul,jetCovector_apply]

abbrev JetPairing := ChartDual →ₗ[ℝ] ChartDual →ₗ[ℝ] ℝ

def scalarJetPair (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) : JetPairing :=
  LinearMap.mk₂ ℝ (M.fluxMatrixRow g H i x)
    (by intros; simp only [fluxMatrixRow,_root_.add_apply,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [fluxMatrixRow,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc])
    (by intros; simp only [fluxMatrixRow,chartFluxPair,_root_.add_apply,mul_add,Finset.sum_add_distrib])
    (by
      intro c ξ η
      simp only [fluxMatrixRow,chartFluxPair,smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring)

def rowJetPair (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) : Fin 4 → JetPairing :=
  Fin.cases (M.scalarJetPair g H i x) (fun k =>
    (2 * Complex.normSq i.areaCoefficient)⁻¹ • wedgeBracket (M.blockForm i x k))

def firstOrderMatrix (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) : SystemMatrix :=
  fun k d => M.rowJetPair g H i x k (jetBasis d.1) (jetBasis d.2)

theorem matrix_pure (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) (a b : GaugeVector) (k : Fin 4) :
    jetAction (M.firstOrderMatrix g H i x) (pureJet a b) k =
      M.rowJetPair g H i x k (jetCovector a) (jetCovector b) := by
  unfold jetAction
  rw [Fintype.sum_prod_type]
  simp only [firstOrderMatrix,pureJet,jetCovector,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun l _ => by ring

theorem rowJetPair_zero (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) (ξ η : ChartDual) :
    M.rowJetPair g H i x 0 ξ η = M.fluxMatrixRow g H i x ξ η := rfl

theorem rowJetPair_succ (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) (k : Fin 3) (ξ η : ChartDual) :
    M.rowJetPair g H i x k.succ ξ η =
      wedgeBracket (M.blockForm i x k) ξ η / (2 * Complex.normSq i.areaCoefficient) := by
  simp only [rowJetPair,Fin.cases_succ,LinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem firstOrderMatrix_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (H : GaugeFrame) (i : ChartIndex) :
    ContDiffOn ℝ ∞ (M.firstOrderMatrix g H i) i.domain := by
  apply contDiffOn_pi.mpr
  intro k
  apply contDiffOn_pi.mpr
  intro d
  unfold firstOrderMatrix
  cases k using Fin.cases with
  | zero => exact M.fluxMatrix_smooth h g H i _ _
  | succ k =>
    simp only [rowJetPair_succ]
    exact M.wedgeMatrix_smooth i k _ _

theorem firstOrderMatrix_bound (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (H : GaugeFrame) {z : Resolved} (F : SurfaceFrame z)
    (coeff : ∀ ξ a, M.fluxMatrixRow g H F.index F.parameter.val ξ (covChart a F.index F.parameter.val) =
        chartFluxPair (M.dualFlux g a) F.index F.parameter.val ξ) :
    ∃ c : ℝ, 0 < c ∧ RankOneBound (M.firstOrderMatrix g H F.index F.parameter.val) c := by
  apply rankOne_of_nonzero
  intro a b ha hb e
  have pos := M.chartSymbolSize_pos h g H F coeff (jetCovector_nonzero ha) (jetCovector_nonzero hb)
  have e₀ := congrFun e 0
  rw [M.matrix_pure,M.rowJetPair_zero,Pi.zero_apply] at e₀
  have ew (k : Fin 3) := congrFun e k.succ
  simp only [matrix_pure,rowJetPair_succ,Pi.zero_apply] at ew
  simp [chartSymbolSize,e₀,ew] at pos

end Ricci5.Kummer.Forms.IndependentMarking
