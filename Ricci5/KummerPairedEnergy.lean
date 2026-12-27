import Ricci5.KummerMarkedProjection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Equality of the positive and negative wedge energies of a global exact two-form. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open scoped Matrix

def positiveEnergy (M : IndependentMarking) (a : RealCovector) (y : Resolved) :=
  M.planeCoeff a y ⬝ᵥ M.pairedDerivative a y

def negativeEnergy (M : IndependentMarking) (a : RealCovector) (y : Resolved) :=
  -formPf (M.negativePart a y) / Complex.normSq (M.atlas.frame y).index.areaCoefficient

theorem positiveEnergy_eq (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (a : RealCovector) (y : Resolved) :
    M.positiveEnergy a y =
      formPf (M.positivePart a y) / Complex.normSq (M.atlas.frame y).index.areaCoefficient := by
  let F := M.atlas.frame y
  let U := fun k => M.markedTest (component k) F.index F.parameter.val
  let v := M.planeCoeff a y
  let A := M.positivePart a y
  let c := Complex.normSq F.index.areaCoefficient
  have z : formPfCross A (tripleMap U v) = 2 * formPf A := by
    change formPfCross A A = _
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
    ring
  rw [cross_linear] at z
  have e (k) : M.pairedDerivative a y k = formPfCross A (U k) / (2*c) :=
    congrFun (M.positivePart_rows h a y).symm k
  change v ⬝ᵥ M.pairedDerivative a y = formPf A / c
  rw [dotProduct,Fin.sum_univ_three,e,e,e,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
    ←add_div,←add_div,z,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem energy_signs (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (a : RealCovector) (y : Resolved) :
    0 ≤ M.positiveEnergy a y ∧ 0 ≤ M.negativeEnergy a y := by
  let F := M.atlas.frame y
  have nn : 0 ≤ formPf (M.positivePart a y) := by
    by_cases hz : M.planeCoeff a y = 0
    · simp [positivePart,hz,formPf,pf]
    exact (M.markedPlane_positive F.index F.parameter.val _ hz).le
  have np : formPf (M.negativePart a y) ≤ 0 := by
    by_cases hz : M.negativePart a y = 0
    · simp [hz,formPf,pf]
    exact (negative_complement _ (M.markedPlane_positive F.index F.parameter.val)
      (M.negativePart_orthogonal h a y) hz).le
  rw [M.positiveEnergy_eq h,negativeEnergy]
  exact ⟨div_nonneg nn (Complex.normSq_nonneg _),
    div_nonneg (neg_nonneg.mpr np) (Complex.normSq_nonneg _)⟩

theorem energy_split (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {a : RealCovector} (ha : SmoothCovector a) (y : Resolved) :
    M.positiveEnergy a y - M.negativeEnergy a y = M.exactSquare a y := by
  let F := M.atlas.frame y
  have z : formPfCross (M.negativePart a y) (M.positivePart a y) = 0 :=
    M.negativePart_orthogonal h a y (M.planeCoeff a y)
  have eq : M.negativePart a y + M.positivePart a y = dOne (covChart a F.index) F.parameter.val :=
    sub_add_cancel _ _
  rw [formPfCross,eq] at z
  rw [M.positiveEnergy_eq h,negativeEnergy,←sub_div,M.exactSquare_frame ha F (M.atlas.frame_active _)]
  congr 1
  linarith

theorem positiveEnergy_continuous (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {a : RealCovector} (ha : SmoothCovector a) :
    Continuous (M.positiveEnergy a) := by
  have ca (i) : Continuous (fun y => M.pairedDerivative a y i) :=
    M.wedgeMoment_continuous ha (e:=component i) rfl
  have cb (i) : Continuous (fun y => M.planeCoeff a y i) :=
    continuous_finsetSum Finset.univ fun j _ => (M.wedgeDensity_inv_smooth h i j).continuous.mul (ca j)
  exact continuous_finsetSum Finset.univ fun i _ => (cb i).mul (ca i)

theorem paired_energy_identity (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {a : RealCovector} (ha : SmoothCovector a) :
    Integrable (M.positiveEnergy a) flatMeasure ∧ Integrable (M.negativeEnergy a) flatMeasure ∧
      (∫ y, M.negativeEnergy a y ∂flatMeasure) = ∫ y, M.positiveEnergy a y ∂flatMeasure := by
  have ip : Integrable (M.positiveEnergy a) flatMeasure :=
    (M.positiveEnergy_continuous h ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ix : Integrable (M.exactSquare a) flatMeasure :=
    (M.testMoment_continuous ha (M.exact_regular ha)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : M.negativeEnergy a = M.positiveEnergy a - M.exactSquare a := by
    funext y
    rw [Pi.sub_apply,←M.energy_split h ha,sub_sub_cancel]
  rw [eq]
  refine ⟨ip,ip.sub ix,?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub ip ix,show (∫ y, M.exactSquare a y ∂flatMeasure) = 0 from
    M.integral_exact_pair ha ha,sub_zero]

end Ricci5.Kummer.Forms.IndependentMarking
