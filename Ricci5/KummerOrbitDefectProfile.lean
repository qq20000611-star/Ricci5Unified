import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitModeTripleCost

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instDefectProfileTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial

/-- Dimensionless radial expression. The two square roots stay positive
even when the scale and the radial variable both tend to zero. -/
def defectScalar (s z c e w h : ℝ) : ℝ :=
  let p := 1 + s^14*z^2*c
  let q := 1 + s^14*z^2*w
  let dp := z*e/2 - s^2*h
  let dq := 1 + s^16*h
  2*h*(Real.sqrt p/Real.sqrt q) +
    w*(s^12*z^2)*(dp + dq*z^2*(w-c)/q)/(Real.sqrt p*Real.sqrt q)

def defectProfile (v : Fin 5 → ℝ) :=
  defectScalar (v 0) (v 1) (cutoff (v 2)) (deriv cutoff (v 2)) (cutoff (v 3)) (v 4)

theorem defectProfile_smooth : ContDiff ℝ ∞ defectProfile := by
  rw [contDiff_iff_contDiffAt]
  intro v
  have der : ContDiff ℝ ∞ (deriv cutoff) := ContDiff.deriv' (cutoff_smooth.of_le (by simp))
  have p (i : Fin 5) : 0 < 1 + v 0^14 * v 1^2 * cutoff (v i) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) (cutoff_nonneg _))
  have co (i : Fin 5) : ContDiffAt ℝ ∞ (fun y : Fin 5 → ℝ => y i) v :=
    (contDiff_apply ℝ ℝ i).contDiffAt
  have sm (i : Fin 5) : ContDiffAt ℝ ∞
      (fun y : Fin 5 → ℝ => 1 + y 0^14 * y 1^2 * cutoff (y i)) v :=
    contDiffAt_const.add ((((co 0).pow 14).mul ((co 1).pow 2)).mul
      (cutoff_smooth.contDiffAt.comp v (co i)))
  have sq (i : Fin 5) := (sm i).sqrt (p i).ne'
  unfold defectProfile defectScalar
  refine (((contDiffAt_const.mul (co 4)).mul ((sq 2).div (sq 3)
    (Real.sqrt_pos.mpr (p 3)).ne'))).add ?_
  apply ContDiffAt.div _ ((sq 2).mul (sq 3))
    (mul_ne_zero (Real.sqrt_pos.mpr (p 2)).ne' (Real.sqrt_pos.mpr (p 3)).ne')
  have c := cutoff_smooth.contDiffAt.comp v (co 2)
  have w := cutoff_smooth.contDiffAt.comp v (co 3)
  have e := der.contDiffAt.comp v (co 2)
  exact (w.mul (((co 0).pow 12).mul ((co 1).pow 2))).mul
    (((((co 1).mul e).div_const 2).sub (((co 0).pow 2).mul (co 4))).add
      ((((contDiffAt_const.add (((co 0).pow 16).mul (co 4))).mul ((co 1).pow 2)).mul
        (w.sub c)).div (sm 3) (p 3).ne'))

theorem defectScalar_identity {s r z c e w h : ℝ} (hr : 0 < r) (hz : z = s/r)
    (hc : 0 ≤ c) (hw : 0 ≤ w) :
    let p := Real.sqrt (r^2 + s^16*c)
    let q := Real.sqrt (r^2 + s^16*w)
    2*h*(p/q) + w*((1+s^16/(2*s*r)*e) - (1+s^16*h)*(p^2/q^2))/(p*q) =
      defectScalar s z c e w h := by
  intro p q
  let P := 1 + s^14*z^2*c
  let Q := 1 + s^14*z^2*w
  have pp : 0 < P := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hc)
  have qp : 0 < Q := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hw)
  have sc (a : ℝ) : r^2+s^16*a = r^2*(1+s^14*z^2*a) := by
    rw [hz]; field_simp
  have pe : p = r*Real.sqrt P := by
    unfold p
    rw [sc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  have qe : q = r*Real.sqrt Q := by
    unfold q
    rw [sc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  have de : s^16/(2*s*r)*e = s^14*(z*e/2) := by
    by_cases hs : s = 0
    · simp [hs]
    rw [hz]; field_simp
  have delta : 1 - P/Q = s^14*z^2*(w-c)/Q := by
    field_simp
    unfold P Q
    ring
  have h1 : (1+s^16/(2*s*r)*e) - (1+s^16*h)*(P/Q) =
      s^14 * ((z*e/2 - s^2*h) + (1+s^16*h)*z^2*(w-c)/Q) := by
    rw [de]
    linear_combination (1+s^16*h) * delta
  have rr : p^2/q^2 = P/Q := by
    rw [pe,qe,mul_pow,mul_pow,Real.sq_sqrt pp.le,Real.sq_sqrt qp.le,
      mul_div_mul_left _ _ (by positivity)]
  rw [rr,h1,pe,qe,mul_div_mul_left _ _ hr.ne']
  congr 1
  change _ = w * (s^12*z^2) * ((z*e/2 - s^2*h) + (1+s^16*h)*z^2*(w-c)/Q) / (Real.sqrt P * Real.sqrt Q)
  rw [show s^14 = s^12*z^2*r^2 by rw [hz];field_simp]
  have p0 := Real.sqrt_pos.mpr pp
  have q0 := Real.sqrt_pos.mpr qp
  field_simp


def defectInput (s : ℝ) (x : C2) : Fin 5 → ℝ :=
  ![s,min 1 (s/radiusSq x),min 3 (radiusSq x/s),
    min 3 (radiusSq x/modeShell),collarProfile modeShell x]

theorem clipped_cutoff (r : ℝ) :
    cutoff (min 3 r) = cutoff r ∧ deriv cutoff (min 3 r) = deriv cutoff r := by
  rcases le_total r 3 with h|h
  · rw [min_eq_right h]
    exact ⟨rfl,rfl⟩
  rw [min_eq_left h,cutoff_outer (by norm_num : (2:ℝ) ≤ 3),cutoff_outer (by linarith : 2 ≤ r),
    deriv_cutoff_outer (by norm_num : (2:ℝ) < 3),deriv_cutoff_outer (by linarith : 2 < r)]
  exact ⟨rfl,rfl⟩

theorem defectProfile_eq {P : BackgroundScale} (ha : P.S^4 = P.a) (hs : P.S < modeShell)
    (x : C2) : axisDefect P modeShell x = defectProfile (defectInput P.S x) := by
  let r := radiusSq x
  have sp := P.hS
  have c := clipped_cutoff (r/P.S)
  have w := clipped_cutoff (r/modeShell)
  change _ = defectScalar P.S (min 1 (P.S/r)) (cutoff (min 3 (r/P.S)))
    (deriv cutoff (min 3 (r/P.S))) (cutoff (min 3 (r/modeShell))) (collarProfile modeShell x)
  rw [c.1,c.2,w.1]
  by_cases h : r < P.S
  · have l := (div_lt_one sp).mpr h
    have k := (div_lt_one modeShell_pos).mpr (h.trans hs)
    have e : capQ P.a P.S x = capQ P.a modeShell x := by
      unfold capQ momentum
      rw [cutoff_inner l.le,cutoff_inner k.le]
    unfold axisDefect defectScalar collarProfile capD Radial.density
    simp only [e,show radiusSq x = r from rfl,cutoff_inner l.le,cutoff_inner k.le,
      deriv_cutoff_inner l,deriv_cutoff_inner k,zero_div,mul_zero,zero_mul,add_zero,
      one_mul,sub_self,div_self (pow_ne_zero 2 (capQ_pos P.ha modeShell_pos x).ne')]
  have hr : 0 < r := sp.trans_le (le_of_not_gt h)
  rw [min_eq_right ((div_le_one hr).mpr (le_of_not_gt h))]
  have g : capD P.a modeShell x = 1 + P.S^16*collarProfile modeShell x := by
    unfold capD Radial.density collarProfile
    rw [←ha,←pow_mul]
    ring
  unfold axisDefect
  dsimp only
  rw [g]
  simp only [capQ,momentum,capD,Radial.density,←ha,←pow_mul]
  exact defectScalar_identity (s:=P.S) (e:=deriv cutoff (r/P.S)) (h:=collarProfile modeShell x) hr rfl (cutoff_nonneg _) (cutoff_nonneg _)


theorem defectInput_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ P : BackgroundScale, ∀ x : C2,
      defectInput P.S x ∈ closedBall 0 B := by
  let K := cutoffDerivativeBound / (2*modeShell^2)
  have kp : 0 ≤ K := div_nonneg cutoffDerivativeBound_spec.1 (by positivity)
  refine ⟨3+K,by positivity,?_⟩
  intro P x
  have sp := P.hS
  have h : P.S ≤ 1 := by have := P.fit; linarith only [this,core_sq_le]
  have xp := radiusSq_nonneg x
  have mp := modeShell_pos
  have a : 0 ≤ min 1 (P.S/radiusSq x) := by positivity
  have b : 0 ≤ min 3 (radiusSq x/P.S) := by positivity
  have c : 0 ≤ min 3 (radiusSq x/modeShell) := by positivity
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_of_pos sp).trans_le (by linarith)
  · exact (abs_of_nonneg a).trans_le ((min_le_left _ _).trans (by linarith))
  · exact (abs_of_nonneg b).trans_le ((min_le_left _ _).trans (by linarith))
  · exact (abs_of_nonneg c).trans_le ((min_le_left _ _).trans (by linarith))
  · exact (collarProfile_bound x).trans (le_add_of_nonneg_left (by norm_num))

theorem defectProfile_uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P Q : BackgroundScale, ∀ x : C2,
      |defectProfile (defectInput P.S x)| ≤ B ∧
      |defectProfile (defectInput P.S x) - defectProfile (defectInput Q.S x)| ≤
        B * ‖defectInput P.S x - defectInput Q.S x‖ := by
  obtain ⟨K,_,hk⟩ := defectInput_bounded
  let S := closedBall (0:Fin 5 → ℝ) K
  have cp : IsCompact S := isCompact_closedBall _ _
  have sm := defectProfile_smooth
  obtain ⟨B,h⟩ := cp.bddAbove_image (sm.continuous.norm.add
    (sm.continuous_fderiv (by simp)).norm).continuousOn
  have bd (v) (hv : v ∈ S) :
      ‖defectProfile v‖ + ‖fderiv ℝ defectProfile v‖ ≤ max 0 B :=
    (h (mem_image_of_mem _ hv)).trans (le_max_right _ _)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro P Q x
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (bd _ (hk P x)),
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=defectProfile)
      (fun z _ => sm.differentiable (by simp) z)
      (fun z hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (bd z hz)) (hk Q x) (hk P x)⟩

end Ricci5.Kummer.Forms.IndependentMarking
