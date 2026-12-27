import Ricci5.KummerRoundTwist

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The round angular metric dominates the marked metric, including the transition annulus. -/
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

def roundSquare (x v : Space4) :=
  sphereSquare x v + (x 0)^2/4 * (v 3 + Real.cos (x 1)*v 2)^2

theorem lifted_round {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (v : Space4) (hv : v 0 = 0) :
    (x 0)^2 / discRoot a (x 0) * flatNorm (liftedAxis a x v) = roundSquare x v := by
  have hp := (euler_disc ha hx).1
  have hd := disc_pos ha hx.1
  have hw := CapMetric.weight_pos (eulerPoint a x).1
  have hor := euler_horizontal ha hx v
  rw [euler_momentum ha hx] at hor
  have hvert : Complex.normSq (vertical (eulerPoint a x) (eulerTangent a x v)) =
      (discRoot a (x 0)*(v 3+Real.cos (x 1)*v 2))^2 := by
    rw [vertical_euler ha hx,Complex.normSq_mul,phase_unit,hv]
    simp only [mul_zero,Complex.ofReal_zero,zero_add,Complex.normSq_mul,Complex.normSq_I,
      one_mul,Complex.normSq_ofReal,sq]
  have d := (capLift_analytic false hp).differentiableAt (by norm_num)
  rw [liftedAxis,northLift,d.fderiv_restrictScalars ℝ]
  change _ * flatNorm (fderiv ℂ (capLift false (eulerPoint a x).2) (eulerPoint a x)
    (eulerTangent a x v)) = _
  rw [(capLift_pullbacks false hp).2,CapMetric.energy,(euler_disc ha hx).2,hvert,roundSquare,←hor]
  field_simp

theorem round_model (P : BackgroundScale) {x : Space4} (hx : x ∈ EguchiHanson.chart P.a)
    (hs : (x 0)^4-P.a^4 < P.S^2) :
    discRoot P.a (x 0) ≤ (x 0)^2 ∧
    Radial.momentum P.a P.S (discRoot P.a (x 0)) = (x 0)^2 ∧
    Radial.density P.a P.S (discRoot P.a (x 0)) = 1 := by
  have d := disc_pos P.ha hx.1
  have he := euler_radius P.ha hx
  rw [(euler_disc P.ha hx).2] at he
  have lt : discRoot P.a (x 0) < P.S := by
    by_contra! le
    linarith only [he,hs,pow_le_pow_left₀ P.hS.le le 2]
  obtain ⟨q,t⟩ := Radial.inner_model P.a P.hS lt
  refine ⟨?_,?_,t⟩
  · nlinarith only [he,d,sq_nonneg (x 0),show 0 ≤ P.a^4 by positivity]
  · rw [q,show (discRoot P.a (x 0))^2+P.a^4=((x 0)^2)^2 by linarith only [he],
        Real.sqrt_sq (sq_nonneg _)]

theorem marked_round (N : Marking) (b : Tip) (e : ℍ)
    {x : Space4} (hx : x ∈ EguchiHanson.chart N.scale.a)
    (hs : (x 0)^4-N.scale.a^4 < N.scale.S^2)
    (v w : Space4) (hv : v 0 = 0) (hw : w 0 = 0) :
    let a := N.scale.a
    (N.field e (.cap b false) (eulerPoint a x) (eulerTangent a x v) (eulerTangent a x w))^2 ≤
      Quaternion.normSq e * (roundSquare x v * roundSquare x w) := by
  intro a
  let p := eulerPoint a x
  let f := twist a (star N.rotation)
  let u := northLift p p
  let D := fun z => fderiv ℝ f u (liftedAxis a x z)
  have ha := N.scale.ha
  have hu := (Quaternion.normSq_star N.rotation).trans N.unit
  have hr : -(1/2:ℝ) ≤ (star N.rotation).re := by simpa using N.band
  obtain ⟨hp,hd⟩ := euler_disc ha hx
  have rad : flatNorm (f u) = discRoot a (x 0) :=
    (twist_norm a hu hr u).trans ((lift_norm false hp hp).trans hd)
  have hn : 0 < flatNorm (f u) := rad.symm ▸ disc_pos ha hx.1
  obtain ⟨le,q,t⟩ := round_model N.scale hx hs
  rw [←rad] at le q t
  have bd (z : Space4) (hz : z 0 = 0) :
      0 ≤ coneEnergy N.scale (f u) (D z) ∧ coneEnergy N.scale (f u) (D z) ≤ roundSquare x z := by
    rw [coneEnergy,q,t,←coneFrame_square]
    refine ⟨add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
      (coneFrame_bound hn (ha.trans hx.1) le _).trans_eq ?_⟩
    rw [rad,show flatNorm (D z) = flatNorm (liftedAxis a x z) from
      angular_rotation ha hx hu hr z hz,lifted_round ha hx z hz]
  rw [Marking.field,capField,ite_eq_right hp]
  have h := cone_calibration N.scale (star N.rotation*e*N.rotation) hn (ha.trans hx.1) q t (D v) (D w)
  rw [map_mul,map_mul,hu,N.unit,one_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (bd v hv).2 (bd w hw).2 (bd w hw).1 ((bd v hv).1.trans (bd v hv).2))
    Quaternion.normSq_nonneg)

end Ricci5.Kummer.Forms.IndependentMarking
