import Ricci5.KummerRoundCalibration

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! On an angular curve the quaternionic marking is a single orthogonal map. -/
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

theorem euler_disc {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a) :
    (eulerPoint a x).2 ≠ 0 ∧ radiusSq (eulerPoint a x) = discRoot a (x 0) := by
  have h : (eulerPoint a x).2 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (fibre_positive ha hx).ne') (norm_pos_iff.mp (by rw [phase_norm_one]; norm_num))
  refine ⟨h,?_⟩
  have hh := (radiusSq_square (eulerPoint a x)).trans (euler_fibreSquare hx)
  exact (sq_eq_sq₀ (radiusSq_pos h).le (disc_pos ha hx.1).le).mp hh

def northLift (p : C2) := capLift false p.2

def liftedAxis (a : ℝ) (x v : Space4) :=
  fderiv ℝ (northLift (eulerPoint a x)) (eulerPoint a x) (eulerTangent a x v)

theorem angular_rotation {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    {q : ℍ} (hq : Quaternion.normSq q = 1) (hr : -(1/2:ℝ) ≤ q.re)
    (v : Space4) (hv : v 0 = 0) :
    let p := eulerPoint a x
    flatNorm (fderiv ℝ (twist a q) (northLift p p) (liftedAxis a x v)) =
      flatNorm (liftedAxis a x v) := by
  intro p
  let u := blend q (transition a (quat (northLift p p)))
  let c := fun t : ℝ => eulerPoint a (x+t • v)
  have h0 : c 0 = p := by simp [c,p]
  have hp : p.2 ≠ 0 := (euler_disc ha hx).1
  have d := (((capLift_analytic false hp).restrict_scalars ℝ).differentiableAt
    (by norm_num)).hasFDerivAt
  have dc : HasDerivAt (northLift p ∘ c) (liftedAxis a x v) 0 :=
    d.comp_hasDerivAt_of_eq 0 (eulerPoint_line ha hx v) h0.symm
  have eq : (twist a q ∘ (northLift p ∘ c)) =ᶠ[𝓝 0] (rotate u ∘ (northLift p ∘ c)) := by
    have near : ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ EguchiHanson.chart a :=
      (show ContinuousAt (fun t : ℝ => x+t • v) 0 by fun_prop).eventually
        ((isOpen_chart a).eventually_mem (by simpa using hx))
    filter_upwards [near] with t ht
    have dl : flatNorm (northLift p (c t)) = flatNorm (northLift p p) := by
      rw [northLift,lift_norm false hp (euler_disc ha ht).1,lift_norm false hp hp,
        (euler_disc ha ht).2,(euler_disc ha hx).2]
      simp [hv]
    have e : transition a (quat (northLift p (c t))) = transition a (quat (northLift p p)) := by
      rw [transition,transition,quat_norm,quat_norm,dl]
    change quat.symm (blend q (transition a (quat (northLift p (c t)))) * _) =
      quat.symm (u * quat (northLift p (c t)))
    rw [e]
    rfl
  have d1 := ((twist_smooth ha hq hr).differentiable (by simp) (northLift p p)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 dc (by simp [h0])
  have d2 := (rotate u).hasFDerivAt.comp_hasDerivAt 0 dc
  rw [d1.unique (d2.congr_of_eventuallyEq eq),←quat_norm,rotate]
  change Quaternion.normSq (quat (quat.symm (u * quat (liftedAxis a x v)))) = _
  rw [quat.apply_symm_apply,map_mul,show Quaternion.normSq u = 1 from
    blend_unit hq hr (transition_range _ _),one_mul,quat_norm]

end Ricci5.Kummer.Forms.IndependentMarking
