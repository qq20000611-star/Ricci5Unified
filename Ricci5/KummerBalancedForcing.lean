import Ricci5.KummerCorrectedPeriods
import Ricci5.KummerMarkedPositivePlane

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Return the symmetric nonlinear system to the original paired operator.
The constant matrix is inverted algebraically. No extra right inverse is assumed. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Matrix Metric
open scoped Quaternion Manifold Matrix.Norms.Operator
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem linearRows_eq (M : IndependentMarking) (A : Mat) (a : Potentials)
    (y : Resolved) (i : Fin 3) :
    M.linearRows A a y i = A *ᵥ M.pairedDerivative (a i) y := by
  let F := M.atlas.frame y
  let U := fun k => M.markedTest (component k) F.index F.parameter.val
  let B := exactTest (a i) F.index F.parameter.val
  let d := 2 * Complex.normSq F.index.areaCoefficient
  funext j
  have e : M.markedTest (axis (A j)) F.index F.parameter.val = tripleMap U (A j) :=
    (M.plane_value F.index F.parameter.val (A j)).symm
  change formPfCross B (M.markedTest (axis (A j)) F.index F.parameter.val) / d =
    ∑ k, A j k * (formPfCross B (U k) / d)
  rw [e,cross_linear,Fin.sum_univ_three]
  ring

def balancedData (M : IndependentMarking) (A : Mat) (a : Potentials) (i : Fin 3)
    (y : Resolved) : Period := A⁻¹ *ᵥ M.gramForcing A a y i

theorem balanced_moments (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) :
    (∀ j, Integrable (fun y => M.balancedData A a i y j) flatMeasure) ∧
    moment (M.balancedData A a i) = 0 := by
  have z := (M.gramForcing_zero_iff h A ha).mpr hn i
  have term (j k : Fin 3) (_ : k ∈ Finset.univ) :
      Integrable (fun y => A⁻¹ j k * M.gramForcing A a y i k) flatMeasure :=
    (M.gramForcing_integral h A ha i k).1.const_mul _
  refine ⟨fun j => integrable_finsetSum _ (term j),?_⟩
  funext j
  have hz (k) : (∫ y, M.gramForcing A a y i k ∂flatMeasure) = 0 := congrFun z k
  simp only [moment,balancedData,mulVec,dotProduct,integral_finsetSum _ (term j),
    integral_const_mul,hz,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

theorem balanced_iff (M : IndependentMarking) {A G : Mat} (hn : A * G * Aᵀ = 1)
    (a : Potentials) :
    (∀ i, M.pairedDerivative (a i) = M.balancedData A a i) ↔
      ∀ y, M.correctedGram A a y = 1 ∧ (M.linearRows A a y)ᵀ = M.linearRows A a y := by
  have r : A * (G * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
  have inv : A⁻¹ = G * Aᵀ := Matrix.inv_eq_right_inv r
  have l : G * Aᵀ * A = 1 := mul_eq_one_comm.mp r
  constructor
  · intro eq y
    apply (M.gram_equation_iff A a y).mp
    funext i
    rw [M.linearRows_eq,eq,balancedData,inv,mulVec_mulVec,r,one_mulVec]
  · intro eq i
    funext y
    have e := congrFun ((M.gram_equation_iff A a y).mpr (eq y)) i
    rw [M.linearRows_eq] at e
    rw [balancedData,←e,inv,mulVec_mulVec,l,one_mulVec]

/-- All nine compatibility conditions hold on the actual common family, for every
smooth input to the nonlinear iteration, without assuming a solution. -/
theorem prescribed_balance {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧
    ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ v, (M v).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        (M v).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M v).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        ∀ α : Potentials, (∀ i, SmoothCovector (α i)) →
          (∀ i, (M v).RegularTest ((M v).correctedTest A α i) ∧
            ∀ {y : Resolved} (F : SurfaceFrame y),
              extDeriv ((M v).correctedTest A α i F.index) F.parameter.val = 0) ∧
          (∀ b side i, Integrable ((M v).correctedDensity A α i b side) ∧
            (∫ z, (M v).correctedDensity A α i b side z) = relativePeriod a p u b i) ∧
          (∀ i, (∀ j, Integrable (fun y => (M v).balancedData A α i y j) flatMeasure) ∧
            moment ((M v).balancedData A α i) = 0) ∧
          (∀ i j, Integrable (fun y => (M v).correctedGram A α y i j) flatMeasure ∧
            (∫ y, (M v).correctedGram A α y i j ∂flatMeasure) = (1 : Mat) i j) ∧
          ((∀ i, (M v).pairedDerivative (α i) = (M v).balancedData A α i) ↔
            ∀ y, (M v).correctedGram A α y = 1 ∧
              ((M v).linearRows A α y)ᵀ = (M v).linearRows A α y) := by
  obtain ⟨ε,d,_,ep,dp,_,family⟩ := prescribed_integrated_gram hc hC
  refine ⟨ε,d,ep,dp,?_⟩
  intro a ha p hp
  obtain ⟨s,M,P,fixed,sol⟩ := family a ha p hp
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu v A
  obtain ⟨_,h,_,_,_,_,_,_,_,_,_,hn,_,_,periods,_⟩ := sol u hu
  refine ⟨h,hn,periods,?_⟩
  intro α hα
  refine ⟨fun i => ⟨(M v).corrected_regular A hα i,fun F => (M v).corrected_closed A hα i F⟩,
    ?_,(M v).balanced_moments h hn hα,?_,(M v).balanced_iff hn α⟩
  · intro b side i
    obtain ⟨intg,eq⟩ := (M v).corrected_period A hα i b side
    exact ⟨intg,eq.trans (periods b side i)⟩
  intro i j
  change A * intersection (relativePeriod a p v) * Aᵀ = 1 at hn
  change (M v).Realizes (relativePeriod a p v) s at h
  simpa only [hn] using (M v).corrected_integral h A hα i j

end Ricci5.Kummer.Forms.IndependentMarking
