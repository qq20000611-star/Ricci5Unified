import Ricci5.KummerShiftFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Measurability of the genuine flux on the 48 radial intervals, without assuming any regularity of a Fourier expansion in the radius. -/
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

theorem cutFlux_continuous (M : IndependentMarking) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {b : RealCovector} (hb : SmoothCovector b) :
    Continuous (M.cutEnergyFlux f b) := by
  rw [show M.cutEnergyFlux f b = fun y =>
      M.testMoment (cutCov f b) (exactTest b) y - f y * M.exactSquare b y from
    funext (M.cutEnergyFlux_eq hf hb)]
  exact (M.testMoment_continuous (cutCov_smooth hf hb) (M.exact_regular hb)).sub
    (hf.continuous.mul (M.testMoment_continuous hb (M.exact_regular hb)))

theorem eulerPoint_measurable (a : ℝ) :
    Measurable (fun z : ℝ × Link.Angle => eulerPoint a (coords z.1 z.2)) := by
  have hp : Continuous EHBolt.phase := by unfold EHBolt.phase; fun_prop
  have h : Continuous (fun z : ℝ × Link.Angle => coords z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [coords] <;> fun_prop
  have ht : Measurable (fun x : Space4 => Real.tan (x 1 / 2)) := by
    simp_rw [Real.tan_eq_sin_div_cos]
    fun_prop
  have he : Measurable (eulerPoint a) := by
    have hd : Continuous (fun x : Space4 => AngularForms.discRoot a (x 0)) := by
      unfold AngularForms.discRoot
      fun_prop
    unfold eulerPoint
    refine Measurable.prodMk ((Complex.continuous_ofReal.measurable.comp ht).mul
      ((hp.comp (show Continuous (fun x : Space4 => -x 2) by fun_prop)).measurable)) ?_
    apply Continuous.measurable
    fun_prop
  exact he.comp h.measurable

theorem fluxDensity_measurable (M : IndependentMarking) {k A R : ℝ}
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R))
    (l : Tip) (a : ℝ) {b : RealCovector} (hb : SmoothCovector b) :
    Measurable (fun z : ℝ × Link.Angle => M.eulerFluxDensity k A R a z.1 l false b z.2) := by
  classical
  let p := fun z : ℝ × Link.Angle => eulerPoint a (coords z.1 z.2)
  let S := p ⁻¹' affineDomain
  have mp := eulerPoint_measurable a
  have ms : MeasurableSet S := affineDomain_open.measurableSet.preimage mp
  let q : S → affineDomain := fun z => ⟨p z.val,z.property⟩
  have mq : Measurable q := (mp.comp measurable_subtype_coe).subtype_mk
  have cf := ((M.cutFlux_continuous sm hb).comp (continuous_chartParam l false)).measurable
  have mf : Measurable (fun z : S => (z.val.1^3 * Real.sin z.val.2.1 / 4) *
      M.cutEnergyFlux (shiftedCut k A R) b (chartParam l false (q z))) :=
    Measurable.mul (by fun_prop) (cf.comp mq)
  exact mf.dite (measurable_const (a := (0:ℝ))) ms

theorem capFlux_measurable (M : IndependentMarking) {k A R : ℝ}
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R)) (β : SmoothPotentialTriple) :
    Measurable (M.capFlux β k A R) := by
  apply measurable_from_prod_countable_right
  intro j
  exact ((M.fluxDensity_measurable sm j.1 (M.tip j.1).scale.a
    (β.property j.2)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict Link.box)).measurable

end Ricci5.Kummer.Forms.IndependentMarking
