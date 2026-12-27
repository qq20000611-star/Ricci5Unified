import Ricci5.KummerShiftPullback
import Ricci5.KummerEulerRestrict

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The tangential form is the actual pullback of the global covector. Its exterior derivative is computed before any Fourier expansion. -/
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


open Ricci5.EguchiHanson EHBolt

def linkPull (a r : ℝ) (i : ChartIndex) (b : RealCovector) : Link.Form :=
  sliceForm (pullOne (eulerPoint a) (covChart b i)) r

theorem linkPull_wedge {a r : ℝ} {z : Link.Angle} (ha : 0 < a)
    (hx : coords r z ∈ EguchiHanson.chart a) (i : ChartIndex)
    (hy : eulerPoint a (coords r z) ∈ i.domain) {b : RealCovector} (hb : SmoothCovector b) :
    Link.Mode.wedge (linkPull a r i b) z = angularPairing a (coords r z) i b := by
  have he := euler_smooth ha hx
  have c : ContDiffAt ℝ ∞ (covChart b i) (eulerPoint a (coords r z)) :=
    hb (i.atParam ⟨_,hy⟩)
  have hp := (pullOne_smoothAt he c).differentiableAt (by simp)
  unfold Link.Mode.wedge linkPull
  rw [slice_wedge hp]
  simp only [dOne_pull he c,pullOne,ContinuousLinearMap.comp_apply,euler_fderiv ha hx]
  rfl

theorem ae_regular_angle :
    ∀ᵐ z : Link.Angle ∂volume.restrict Link.box, z.1 ∈ Ioo (0:ℝ) Real.pi := by
  have h : ∀ᵐ x ∂volume.restrict Link.polar, x ∈ Ioo (0:ℝ) Real.pi := by
    rw [show volume.restrict Link.polar = volume.restrict (Ioo (0:ℝ) Real.pi)
      from Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  exact Measure.quasiMeasurePreserving_fst.ae h

open Classical in
def eulerFluxDensity (M : IndependentMarking) (k A R a r : ℝ) (l : Tip) (side : Bool)
    (b : RealCovector) (z : Link.Angle) :=
  let p := eulerPoint a (coords r z)
  if h : p ∈ affineDomain then
    (r^3 * Real.sin z.1 / 4) * M.cutEnergyFlux (shiftedCut k A R) b (chartParam l side ⟨p,h⟩)
  else 0

theorem eulerFlux_integral (M : IndependentMarking) {k A R r : ℝ} (P : BackgroundScale)
    (hA : P.a ≤ A) (hr : P.a < r) (hs : r^4-P.a^4 < P.S^2)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R))
    (l : Tip) (side : Bool) {b : RealCovector} (hb : SmoothCovector b) :
    Link.integral (M.eulerFluxDensity k A R P.a r l side b) =
      -deriv (trimPower (clipLevel k R) (A^4-P.a^4)) r *
        Link.integral (Link.Mode.wedge (linkPull P.a r (.cap l side) b)) := by
  unfold Link.integral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_regular_angle] with z hz
  have hx : coords r z ∈ EguchiHanson.chart P.a := ⟨hr,hz⟩
  have hy := euler_inside P hx hs
  dsimp only [eulerFluxDensity]
  rw [dite_eq_left hy,linkPull_wedge P.ha hx (.cap l side) hy hb]
  exact M.shifted_flux_pullback P.ha hA sm l side hx hy hb

theorem eulerFlux_bound (M : IndependentMarking) {k A R r : ℝ} (P : BackgroundScale)
    (hA : P.a ≤ A) (hr : P.a < r) (hs : r^4-P.a^4 < P.S^2)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R))
    (l : Tip) (side : Bool) {b : RealCovector} (hb : SmoothCovector b)
    (hu : linkAdmissible (linkPull P.a r (.cap l side) b)) :
    |Link.integral (M.eulerFluxDensity k A R P.a r l side b)| ≤
      3/4 * Link.Mode.power (A^4-P.a^4) r *
        Link.integral (Link.Mode.tangential P.a r (linkPull P.a r (.cap l side) b)) := by
  rw [M.eulerFlux_integral P hA hr hs sm l side hb,neg_mul,abs_neg]
  exact trim_weighted_link P.ha hr (sub_nonneg.mpr (pow_le_pow_left₀ P.ha.le hA 4)) _ _ hu

end Ricci5.Kummer.Forms.IndependentMarking
