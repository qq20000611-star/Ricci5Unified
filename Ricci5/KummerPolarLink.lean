import Ricci5.KummerPrescribedPolarControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A link condition insensitive to the values assigned by the affine coordinates at the poles. -/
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


open Ricci5.EguchiHanson

def integralLink (a r : ℝ) (u : Link.Form) : Prop :=
  (2/r) * |Link.integral (Link.Mode.wedge u)| ≤
    Link.integral (Link.Mode.tangential a r u)

theorem integralLink_of_admissible {a r : ℝ} (ha : 0 < a) (hr : a < r)
    {u : Link.Form} (hu : linkAdmissible u) : integralLink a r u := by
  have hp := ha.trans hr
  apply (mul_le_mul_of_nonneg_left hu.2.2 (show 0 ≤ 2/r by positivity)).trans
  unfold Link.integral
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hu.2.1.const_mul _) (Link.Mode.metric_int ha hr u hu.1 hu.2.1)
    Link.measurable_box (fun z hz => (Link.Mode.metric_bounds ha hr u z hz).1)

theorem integralLink_of_limit {a r : ℝ} {u : Link.Form} (v : ℕ → Link.Form)
    (hv : ∀ n, integralLink a r (v n))
    (hw : Tendsto (fun n => Link.integral (Link.Mode.wedge (v n))) atTop
      (𝓝 (Link.integral (Link.Mode.wedge u))))
    (he : Tendsto (fun n => Link.integral (Link.Mode.tangential a r (v n))) atTop
      (𝓝 (Link.integral (Link.Mode.tangential a r u)))) :
    integralLink a r u :=
  le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hw.abs) he hv

theorem integralLink_of_regular {a r : ℝ} {u v : Link.Form} (hv : integralLink a r v)
    (eq : ∀ z : Link.Angle, z.1 ∈ Ioo (0:ℝ) Real.pi →
      (∀ j, u j z = v j z) ∧ (∀ j, Link.exterior u j z = Link.exterior v j z)) :
    integralLink a r u := by
  have ew : Link.integral (Link.Mode.wedge u) = Link.integral (Link.Mode.wedge v) := by
    apply integral_congr_ae
    filter_upwards [ae_regular_angle] with z hz
    simp only [Link.Mode.wedge,Link.dot,(eq z hz).1,(eq z hz).2]
  have et : Link.integral (Link.Mode.tangential a r u) =
      Link.integral (Link.Mode.tangential a r v) := by
    apply integral_congr_ae
    filter_upwards [ae_regular_angle] with z hz
    simp only [Link.Mode.tangential,(eq z hz).2]
  unfold integralLink
  rw [ew,et]
  exact hv

theorem integralLink_rate {a r δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ)
    (L : ℝ) {u : Link.Form} (hu : integralLink a r u) :
    |deriv (trimPower L δ) r * Link.integral (Link.Mode.wedge u)| ≤
      (3/4) * Link.Mode.power δ r * Link.integral (Link.Mode.tangential a r u) := by
  have hp : 0 < Link.Mode.power δ r := Real.rpow_pos_of_pos (by positivity) _
  refine (trim_rate hd hr L _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (Link.Mode.rate hd hr) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Ricci5.Kummer.Forms.IndependentMarking
