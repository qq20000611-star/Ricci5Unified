import Ricci5.KummerPrescribedIntegralControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A unit determinant coframe for the exact cone and its sharp upper metric bound. -/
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

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

def coneFrame (x : C2) (r : ℝ) (v : C2) : C2 :=
  ((r / flatNorm x : ℝ) • area x v, (1/r : ℝ) • radialLinear x v)

theorem coneFrame_square {x : C2} {r : ℝ} (v : C2) :
    flatNorm (coneFrame x r v) = flatEnergy (r^2) 1 x v := by
  simp only [coneFrame,flatNorm,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,
    flatEnergy,←sq,div_pow,one_pow]

theorem coneFrame_area {x : C2} {r : ℝ} (hx : 0 < flatNorm x) (hr : 0 < r) (v w : C2) :
    area (coneFrame x r v) (coneFrame x r w) = -(area v w) := by
  have q : area x v * radialLinear x w - radialLinear x v * area x w =
      -(flatNorm x : ℂ) * area v w := by
    simp only [flatNorm,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self,area,
      radialLinear,Complex.star_def]
    ring
  have nz : (flatNorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  change (coneFrame x r v).1 * (coneFrame x r w).2 -
    (coneFrame x r v).2 * (coneFrame x r w).1 = _
  simp only [coneFrame,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  linear_combination q

theorem coneFrame_bound {x : C2} {r : ℝ} (hx : 0 < flatNorm x) (hr : 0 < r)
    (le : flatNorm x ≤ r^2) (v : C2) :
    flatNorm (coneFrame x r v) ≤ r^2 / flatNorm x * flatNorm v := by
  rw [coneFrame_square]
  have h : 1/r^2 ≤ r^2/(flatNorm x)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←sq]
    exact pow_le_pow_left₀ hx.le le 2
  unfold flatEnergy
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _))).trans_eq ?_
  rw [←mul_add,flat_lagrange_identity]
  field_simp

theorem flat_calibration (e : ℍ) (v w : C2) :
    (euclidean e v w)^2 ≤ Quaternion.normSq e * (flatNorm v * flatNorm w) := by
  let z := radialLinear v w
  let t := area v w
  have h := flat_lagrange_identity v w
  change Complex.normSq t + Complex.normSq z = _ at h
  have he : euclidean e v w = e.imI*z.im + e.imJ*t.re + e.imK*t.im := by
    simp [euclidean,euclideanFrame,HermitianCoframe.pair,z,t,radialLinear]
  rw [he,←h,Quaternion.normSq_def',Complex.normSq_apply,Complex.normSq_apply]
  nlinarith only [sq_nonneg (e.imI*t.re-e.imJ*z.im),sq_nonneg (e.imI*t.im-e.imK*z.im),
    sq_nonneg (e.imJ*t.im-e.imK*t.re),sq_nonneg (e.imI*z.re),sq_nonneg (e.imJ*z.re),
    sq_nonneg (e.imK*z.re),sq_nonneg (e.re*t.re),sq_nonneg (e.re*t.im),
    sq_nonneg (e.re*z.re),sq_nonneg (e.re*z.im)]

end Ricci5.Kummer.Forms.IndependentMarking
