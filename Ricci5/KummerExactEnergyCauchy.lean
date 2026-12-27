import Ricci5.KummerSmoothStepDifference
import Ricci5.KummerUniformPairedEnergy
import Mathlib.Algebra.QuadraticDiscriminant

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The intrinsic quadratic density of an exact two-form and its wedge pairing.
The negative summand is reflected before taking the discriminant. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

def exactEnergy (M : IndependentMarking) (a : RealCovector) (y : Resolved) :=
  M.positiveEnergy a y + M.negativeEnergy a y

theorem exactEnergy_nonneg (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (a : RealCovector) (y : Resolved) : 0 ≤ M.exactEnergy a y :=
  add_nonneg (M.energy_signs h a y).1 (M.energy_signs h a y).2

theorem exactEnergy_integral (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {a : RealCovector} (ha : SmoothCovector a) :
    Integrable (M.exactEnergy a) flatMeasure ∧
    (∫ y, M.exactEnergy a y ∂flatMeasure) = 2 * ∫ y, M.negativeEnergy a y ∂flatMeasure := by
  obtain ⟨ip,im,eq⟩ := M.paired_energy_identity h ha
  exact ⟨ip.add im,by unfold exactEnergy; rw [integral_add ip im,eq,two_mul]⟩

theorem pf_cross_sum (U V X Y : Two) :
    formPfCross (U+V) (X+Y) = formPfCross U X + formPfCross U Y +
      formPfCross V X + formPfCross V Y := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
  ring

theorem plane_pf_cauchy (L : Period →ₗ[ℝ] Two) (pos : ∀ v, v ≠ 0 → 0 < formPf (L v))
    (u v : Period) (B C : Two)
    (ob : ∀ x, formPfCross B (L x) = 0) (oc : ∀ x, formPfCross C (L x) = 0) :
    (formPfCross (L u) (L v) + formPfCross B C)^2 ≤
      4 * (formPf (L u) - formPf B) * (formPf (L v) - formPf C) := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro t
  have hp : 0 ≤ formPf (L (t • u + v)) := by
    by_cases e : t • u + v = 0
    · simp [e,formPf,pf]
    exact (pos _ e).le
  have orth (x) : formPfCross (t • B + (-1:ℝ) • C) (L x) = 0 := by
    calc
      _ = t * formPfCross B (L x) - formPfCross C (L x) := by
        simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply]
        ring
      _ = 0 := by rw [ob,oc];ring
  have hn : formPf (t • B + (-1:ℝ) • C) ≤ 0 := by
    by_cases e : t • B + (-1:ℝ) • C = 0
    · simp [e,formPf,pf]
    exact (negative_complement L pos orth e).le
  rw [map_add,map_smul,←one_smul ℝ (L v),pf_polynomial] at hp
  rw [pf_polynomial] at hn
  linarith only [hp,hn]

theorem exact_pair_cauchy (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (a b : RealCovector) (y : Resolved) :
    (M.testMoment a (exactTest b) y)^2 ≤ M.exactEnergy a y * M.exactEnergy b y := by
  let F := M.atlas.frame y
  let L := M.markedPlane F.index F.parameter.val
  let d := Complex.normSq F.index.areaCoefficient
  let P := fun a => M.positivePart a y
  let N := fun a => M.negativePart a y
  have split (u) : exactTest u F.index F.parameter.val = P u + N u := by
    change _ = P u + (_ - P u)
    rw [add_sub_cancel]
    rfl
  have orth (u v) : formPfCross (N u) (P v) = 0 :=
    M.negativePart_orthogonal h u y (M.planeCoeff v y)
  have bd : (formPfCross (P a) (P b) + formPfCross (N a) (N b))^2 ≤
      4 * (formPf (P a) - formPf (N a)) * (formPf (P b) - formPf (N b)) :=
    plane_pf_cauchy L (M.markedPlane_positive _ _) (M.planeCoeff a y) (M.planeCoeff b y)
      (N a) (N b) (M.negativePart_orthogonal h a y) (M.negativePart_orthogonal h b y)
  have es (u) : M.exactEnergy u y = (formPf (P u) - formPf (N u)) / d := by
    rw [exactEnergy,M.positiveEnergy_eq h,negativeEnergy,←add_div]
    rfl
  rw [es,es]
  change (formPfCross (exactTest a F.index F.parameter.val)
    (exactTest b F.index F.parameter.val) / (2*d))^2 ≤ _
  rw [split,split,pf_cross_sum,cross_commute (P a) (N b),orth,orth,add_zero,add_zero]
  calc
    _ ≤ (4 * (formPf (P a) - formPf (N a)) * (formPf (P b) - formPf (N b))) / (2*d)^2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right bd (sq_nonneg _)
    _ = _ := by
      have nz : 2*d ≠ 0 := area_nonzero _
      have hn := right_ne_zero_of_mul nz
      field_simp
      ring

end Ricci5.Kummer.Forms.IndependentMarking
