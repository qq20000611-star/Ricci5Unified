import Ricci5.KummerShiftSupport
import Ricci5.KummerCriticalLinks

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Exact chart pullback of the truncated weight. The derivative on a model link retains the factor three quarters even across the scalar cutoff. -/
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

def trimPower (L δ : ℝ) (r : ℝ) :=
  Radial.slopeCut L (Link.Mode.power δ r)

theorem trim_deriv {δ r : ℝ} (hd : 0 ≤ δ) (hr : 0 < r) (L : ℝ) :
    deriv (trimPower L δ) r =
      (1-Radial.cutoff (Link.Mode.power δ r / L)) * deriv (Link.Mode.power δ) r := by
  have h := (Link.Mode.power_deriv hd hr).differentiableAt.hasDerivAt
  exact ((Radial.slopeCut_deriv L _).comp r h).deriv

theorem trim_rate {δ r : ℝ} (hd : 0 ≤ δ) (hr : 0 < r) (L q : ℝ) :
    |deriv (trimPower L δ) r * q| ≤ |deriv (Link.Mode.power δ) r * q| := by
  rw [trim_deriv hd hr L, mul_assoc, abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr (Radial.cutoff_le_one _))]
  exact sub_le_self _ (Radial.cutoff_nonneg _)

theorem trim_weighted_link {a r δ : ℝ} (ha : 0 < a) (hr : a < r) (hd : 0 ≤ δ)
    (L : ℝ) (u : Link.Form) (hu : linkAdmissible u) :
    |deriv (trimPower L δ) r * Link.integral (Link.Mode.wedge u)| ≤
      (3/4) * Link.Mode.power δ r * Link.integral (Link.Mode.tangential a r u) :=
  (trim_rate hd (ha.trans hr) L _).trans
    (Link.Mode.weighted_link ha hr hd u hu.1 hu.2.1 hu.2.2)

theorem shifted_chart {A : ℝ} (ha : 0 < A) (k R a r : ℝ)
    (b : Tip) (side : Bool) (x : affineDomain)
    (rad : r^4 = a^4 + (radiusSq x.val)^2) :
    criticalWeight A (chartParam b side x) = Link.Mode.power (A^4-a^4) r ∧
    shiftedCut k A R (chartParam b side x) = trimPower (clipLevel k R) (A^4-a^4) r := by
  have h : criticalWeight A (chartParam b side x) = Link.Mode.power (A^4-a^4) r := by
    rw [critical_formula ha, fourth_chart, Link.Mode.power, rad,
      show a^4+(radiusSq x.val)^2+(A^4-a^4) = A^4+(radiusSq x.val)^2 by ring]
  exact ⟨h,congrArg (Radial.slopeCut (clipLevel k R)) h⟩

theorem shifted_chart_derivative {A a r : ℝ} (ha : 0 < a) (hA : a ≤ A) (hr : 0 < r)
    (k R : ℝ) (b : Tip) (side : Bool) (x : ℝ → affineDomain)
    (rad : ∀ᶠ t in 𝓝 r, t^4 = a^4 + (radiusSq (x t).val)^2) :
    deriv (fun t => shiftedCut k A R (chartParam b side (x t))) r =
      (1-Radial.cutoff (Link.Mode.power (A^4-a^4) r / clipLevel k R)) *
      deriv (Link.Mode.power (A^4-a^4)) r := by
  have h : (fun t => shiftedCut k A R (chartParam b side (x t))) =ᶠ[𝓝 r]
      trimPower (clipLevel k R) (A^4-a^4) := by
    filter_upwards [rad] with t ht
    exact (shifted_chart (ha.trans_le hA) k R a t b side _ ht).2
  rw [h.deriv_eq, trim_deriv (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hA 4)) hr]

end Ricci5.Kummer.Forms.IndependentMarking
