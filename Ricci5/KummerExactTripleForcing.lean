import Ricci5.KummerExactTripleGram

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The symmetric fixed-point equation has no residual harmonic obstruction:
Stokes gives zero moments even for the full quadratic forcing. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Matrix
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def gramForcing (M : IndependentMarking) (A : Mat) (a : Potentials) (y : Resolved) : Mat :=
  (1/2 : ℝ) • (1 - M.axisGram A y - M.quadraticRows a y)

theorem axis_symmetric (M : IndependentMarking) (A : Mat) (y : Resolved) :
    (M.axisGram A y)ᵀ = M.axisGram A y := by
  ext i j
  rw [transpose_apply,axisGram,axisGram]
  rw [add_comm (axis (A j)) (axis (A i))]
  ring

theorem quadratic_symmetric (M : IndependentMarking) (a : Potentials) (y : Resolved) :
    (M.quadraticRows a y)ᵀ = M.quadraticRows a y := by
  ext i j
  simp only [transpose_apply,quadraticRows,testMoment,testCoordinate,exactTest,formPfCross]
  rw [add_comm]
  ring

theorem gramForcing_symmetric (M : IndependentMarking) (A : Mat) (a : Potentials) (y : Resolved) :
    (M.gramForcing A a y)ᵀ = M.gramForcing A a y := by
  rw [gramForcing,transpose_smul,transpose_sub,transpose_sub,transpose_one,
    M.axis_symmetric,M.quadratic_symmetric]

/-- Both directions, including the symmetry condition on the nine linear pairings. -/
theorem gram_equation_iff (M : IndependentMarking) (A : Mat) (a : Potentials) (y : Resolved) :
    M.linearRows A a y = M.gramForcing A a y ↔
      M.correctedGram A a y = 1 ∧ (M.linearRows A a y)ᵀ = M.linearRows A a y := by
  rw [M.corrected_expansion]
  constructor
  · intro h
    rw [h,M.gramForcing_symmetric]
    refine ⟨?_,rfl⟩
    unfold gramForcing
    module
  · rintro ⟨h,e⟩
    rw [e] at h
    unfold gramForcing
    rw [←h]
    module

theorem linear_integral (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i j : Fin 3) :
    Integrable (fun y => M.linearRows A a y i j) flatMeasure ∧
    (∫ y, M.linearRows A a y i j ∂flatMeasure) = 0 :=
  ⟨(M.wedgeMoment_continuous (ha i) (e:=axis (A j)) rfl).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),M.integral_wedgeMoment (ha i) (e:=axis (A j)) rfl⟩

theorem quadratic_integral (M : IndependentMarking) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i j : Fin 3) :
    Integrable (fun y => M.quadraticRows a y i j) flatMeasure ∧
    (∫ y, M.quadraticRows a y i j ∂flatMeasure) = 0 :=
  ⟨(M.testMoment_continuous (ha i) (M.exact_regular (ha j))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),M.integral_exact_pair (ha i) (ha j)⟩

theorem corrected_integral (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) (i j : Fin 3) :
    Integrable (fun y => M.correctedGram A a y i j) flatMeasure ∧
    (∫ y, M.correctedGram A a y i j ∂flatMeasure) = (A * intersection p * Aᵀ) i j := by
  obtain ⟨ib,eb⟩ := M.axis_integral h A i j
  obtain ⟨il,el⟩ := M.linear_integral A ha i j
  obtain ⟨ir,er⟩ := M.linear_integral A ha j i
  obtain ⟨iq,eq⟩ := M.quadratic_integral ha i j
  simp only [M.corrected_expansion,Matrix.add_apply,transpose_apply]
  refine ⟨(ib.add (il.add ir)).add iq,?_⟩
  have ilr : Integrable (fun y => M.linearRows A a y i j + M.linearRows A a y j i) flatMeasure :=
    il.add ir
  have ial : Integrable (fun y => M.axisGram A y i j +
      (M.linearRows A a y i j + M.linearRows A a y j i)) flatMeasure := ib.add ilr
  rw [integral_add ial iq,integral_add ib ilr,integral_add il ir,
    el,er,eb,eq,add_zero,add_zero,add_zero]

theorem gramForcing_integral (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) (i j : Fin 3) :
    Integrable (fun y => M.gramForcing A a y i j) flatMeasure ∧
    (∫ y, M.gramForcing A a y i j ∂flatMeasure) =
      (1/2:ℝ) * ((1:Mat) i j - (A * intersection p * Aᵀ) i j) := by
  obtain ⟨ib,eb⟩ := M.axis_integral h A i j
  obtain ⟨iq,eq⟩ := M.quadratic_integral ha i j
  simp only [gramForcing,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  have ic : Integrable (fun _ : Resolved => (1:Mat) i j) flatMeasure := integrable_const _
  refine ⟨((ic.sub' ib).sub iq).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub (ic.sub' ib) iq,integral_sub ic ib,eb,eq,sub_zero,
    integral_const,probReal_univ,one_smul]

theorem gramForcing_zero_iff (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) :
    (∀ i, moment (fun y => M.gramForcing A a y i) = 0) ↔ A * intersection p * Aᵀ = 1 := by
  constructor
  · intro hz
    ext i j
    have e : (∫ y, M.gramForcing A a y i j ∂flatMeasure) = 0 := congrFun (hz i) j
    rw [(M.gramForcing_integral h A ha i j).2] at e
    linarith
  · intro hn i
    funext j
    change (∫ y, M.gramForcing A a y i j ∂flatMeasure) = 0
    rw [(M.gramForcing_integral h A ha i j).2,hn,sub_self,mul_zero]

end Ricci5.Kummer.Forms.IndependentMarking
