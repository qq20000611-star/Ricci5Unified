import Ricci5.KummerRoundRestriction

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! In three dimensions every bivector is simple. Apply the calibration once to all three entries. -/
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

theorem three_comass (a b c K : ℝ)
    (h : ∀ i j k l m n : ℝ, ((j*n-k*m)*a+(k*l-i*n)*b+(i*m-j*l)*c)^2 ≤
      K * ((i^2+j^2+k^2)*(l^2+m^2+n^2))) : a^2+b^2+c^2 ≤ K := by
  let d := a^2+b^2
  let t := d+c^2
  by_cases z : d = 0
  · change d+c^2 ≤ K
    rw [z,zero_add]
    simpa using h 1 0 0 0 1 0
  have dp : 0 < d := lt_of_le_of_ne (by unfold d; positivity) (Ne.symm z)
  have tp : 0 < t := add_pos_of_pos_of_nonneg dp (sq_nonneg _)
  have hh := h b (-a) 0 (a*c) (b*c) (-d)
  apply le_of_mul_le_mul_right _ (show 0 < d^2*t by positivity)
  calc
    t * (d^2*t) = ((-a * -d - 0 * (b*c))*a + (0*(a*c)-b * -d)*b +
        (b*(b*c) - -a*(a*c))*c)^2 := by unfold t d; ring
    _ ≤ _ := hh
    _ = _ := by unfold t d; ring

def roundAxis (x : Space4) (i j k : ℝ) : Space4 :=
  (Real.sin (x 1)*i) • EHBolt.axis 1 + j • EHBolt.axis 2 +
    (Real.sin (x 1)*k - Real.cos (x 1)*j) • EHBolt.axis 3

theorem roundAxis_eval (x : Space4) (i j k : ℝ) :
    roundAxis x i j k 0 = 0 ∧
    roundSquare x (roundAxis x i j k) =
      ((x 0)^2/4 * Real.sin (x 1)^2) * (i^2+j^2+k^2) := by
  simp [roundSquare,sphereSquare,roundAxis,EHBolt.axis,Fin.ext_iff]
  ring

theorem roundAxis_pair {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (B : Two) (i j k l m n : ℝ) :
    let s := Real.sin (x 1)
    let c := Real.cos (x 1)
    let u := angularRows a x B
    B ![eulerTangent a x (roundAxis x i j k),eulerTangent a x (roundAxis x l m n)] =
      (j*n-k*m)*(s*u 0)+(k*l-i*n)*(s^2*u 1)+(i*m-j*l)*(s*(u 2+c*u 1)) := by
  intro s c u
  let E := eulerAxes a x
  have de (i j k : ℝ) : eulerTangent a x (roundAxis x i j k) =
      (s*i) • E 1 + j • E 2 + (s*k-c*j) • E 3 := by
    rw [← euler_fderiv ha hx,roundAxis,map_add,map_add,map_smul,map_smul,map_smul]
    simp only [euler_fderiv ha hx]
    rfl
  have h₀ : twoEvaluation B (E 2) (E 3) = u 0 := rfl
  have h₁ : twoEvaluation B (E 3) (E 1) = u 1 := rfl
  have h₂ : twoEvaluation B (E 1) (E 2) = u 2 := rfl
  rw [de,de,←twoEvaluation_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    twoEvaluation_self,twoEvaluation_skew B (E 3) (E 2),twoEvaluation_skew B (E 1) (E 3),
    twoEvaluation_skew B (E 2) (E 1),h₀,h₁,h₂]
  ring

theorem round_comass {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (B : Two) (K : ℝ) (cal : ∀ v w : Space4, v 0 = 0 → w 0 = 0 →
      (B ![eulerTangent a x v,eulerTangent a x w])^2 ≤ K * (roundSquare x v * roundSquare x w)) :
    let u := angularRows a x B
    let s := Real.sin (x 1)
    let c := Real.cos (x 1)
    2/(x 0) * ((u 0 ^ 2+s^2*u 1 ^ 2+(u 2+c*u 1)^2)/s) ≤
      ((x 0)^3*s/8)*K := by
  intro u s c
  have rp := ha.trans hx.1
  have sp : 0 < s := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  have h := three_comass (s*u 0) (s^2*u 1) (s*(u 2+c*u 1)) (K*((x 0)^2/4*s^2)^2)
  have bd := h (by
    intro i j k l m n
    have t := cal _ _ (roundAxis_eval x i j k).1 (roundAxis_eval x l m n).1
    rw [roundAxis_pair ha hx,(roundAxis_eval x i j k).2,(roundAxis_eval x l m n).2] at t
    exact t.trans_eq (by unfold s; ring))
  apply le_of_mul_le_mul_left _ (show 0 < x 0*s^3/2 by positivity)
  convert bd using 1 <;> field_simp
  ring

end Ricci5.Kummer.Forms.IndependentMarking
