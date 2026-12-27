import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitFixedOverlap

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
local instance instCollarProbeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def modeShell : ℝ := (coreRadius/4)^2

theorem modeShell_pos : 0 < modeShell := by unfold modeShell; core_bound

def largerShell (P : BackgroundScale) : BackgroundScale where
  a := P.a
  S := max P.S modeShell
  ha := P.ha
  hS := lt_max_of_lt_left P.hS
  fit := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact max_lt P.fit (by unfold modeShell; core_bound)
  small := P.small.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ P.hS.le (le_max_left _ _) 2) (by norm_num))

def collarMark (m : Marking) : Marking :=
  ⟨largerShell m.scale,m.rotation,m.unit,m.band,m.fits.trans (le_max_left _ _)⟩

def collarAtlas (M : IndependentMarking) : IndependentMarking :=
  ⟨M.tip,largerShell M.atlas,fun b => (M.covers b).trans (le_max_left _ _)⟩

def comparisonTest (M : IndependentMarking) (b : Tip) :=
  fixedTest (collarMark (M.tip b)) b (M.tip b).scale.a

theorem collar_admissible {m : Marking} (hs : m.scale.S < modeShell) :
    AxisRange (collarMark m) m.scale.a :=
  ⟨m.scale.ha,m.fits.trans_lt (hs.trans_le (le_max_right _ _)),(largerShell m.scale).small⟩

theorem comparison_probe {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) : M.collarAtlas.ClosedProbe (M.comparisonTest b) :=
  fixedTest_probe (collar_admissible hs) _ _ (max_le_max (M.covers b) le_rfl)

theorem comparison_pair {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (c : Tip) :
    M.collarAtlas.representsPair (M.collarAtlas.atFrame (M.comparisonTest b))
      (M.collarAtlas.seedField c) (if c = b then -1/2 else 0) := by
  have a := (comparison_probe hs).seed_dual c
  unfold comparisonTest at *
  rw [(fixedTest_period (collar_admissible hs) b c false).2] at a
  split <;> simp_all only [ite_true,ite_false,mul_one,mul_zero]

theorem comparison_outer {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (s : Bool) {x : C2} (hx : 2*modeShell < radiusSq x) :
    M.comparisonTest b (.cap b s) x = 0 := by
  simp only [comparisonTest,fixedTest,ite_true]
  apply fixedMode_outer (collar_admissible hs)
  simpa only [collarMark,largerShell,max_eq_right hs.le] using hx

theorem comparison_inner {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (s : Bool) {x : C2}
    (hx : radiusSq x < (M.tip b).scale.S) (e : ℍ) :
    formPfCross (M.markedTest e (.cap b s) x) (M.comparisonTest b (.cap b s) x) = 0 := by
  let m := M.tip b
  let n := collarMark m
  let E := star m.rotation * e * m.rotation
  have h := collar_admissible hs
  have z := fixedMode_cross h b s x E
  have small : radiusSq x < n.scale.S := hx.trans_le (le_max_left _ _)
  rw [collarProfile,Radial.deriv_cutoff_inner ((div_lt_one n.scale.hS).mpr small)] at z
  have eq : M.markedTest e (.cap b s) x =
      bundled (fixedCap n (axisScale n m.scale.a).scale b s E) x := by
    change bundled (fixedCap n m.scale b s E) x = _
    obtain ⟨i,f,_,hr,ev⟩ := fixedCap_transport n b s x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [show v = ![v 0,v 1] by funext j;fin_cases j <;> rfl,
      bundled_apply (fixedCap_exact _ _ _ _ _ _),bundled_apply (fixedCap_exact _ _ _ _ _ _),
      ev.self_of_nhds.2,ev.self_of_nhds.2,reference_value,reference_value]
    have a := Radial.inner_model m.scale.a m.scale.hS (hr.trans_lt hx)
    have d := Radial.inner_model m.scale.a n.scale.hS (hr.trans_lt small)
    have q : AxisRange n m.scale.a := h
    simp only [chartFrame,metricFrame,capQ,capD,(axisScale_spec q).1,(axisScale_spec q).2,
      a.1,a.2,d.1,d.2]
  rw [eq]
  simpa only [comparisonTest,fixedTest,ite_true,zero_div,mul_zero] using z


theorem comparison_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p u : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖u‖ ≤ c/4 →
      ∀ {M : IndependentMarking} {σ : Tip → Bool},
        M.Realizes (relativePeriod (R^8) p u) σ → ∀ b : Tip,
        (M.tip b).scale.S < modeShell ∧
        M.collarAtlas.ClosedProbe (M.comparisonTest b) ∧
        (∀ i s, Integrable (restrictionDensity (M.comparisonTest b) i s) ∧
          (∫ z, restrictionDensity (M.comparisonTest b) i s z) = if i = b then 1 else 0) ∧
        (∀ i, M.collarAtlas.representsPair (M.collarAtlas.atFrame (M.comparisonTest b))
          (M.collarAtlas.seedField i) (if i = b then -1/2 else 0)) ∧
        (∀ s x, 2*modeShell < radiusSq x → M.comparisonTest b (.cap b s) x = 0) ∧
        ∀ s x, radiusSq x < (M.tip b).scale.S → ∀ e,
          formPfCross (M.markedTest e (.cap b s) x) (M.comparisonTest b (.cap b s) x) = 0 := by
  have ev : ∀ᶠ R : ℝ in 𝓝 0, shiftFactor c C * R^8 < modeShell^4 :=
    (continuous_const.mul (continuous_id.pow 8)).continuousAt.eventually_lt continuousAt_const
      (by simpa using pow_pos modeShell_pos 4)
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨ε,ep,?_⟩
  intro R hr p u band hu M σ real b
  have bound : shiftFactor c C * R^8 < modeShell^4 :=
    inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2))
  have hs : (M.tip b).scale.S < modeShell := by
    apply (pow_lt_pow_iff_left₀ (M.tip b).scale.hS.le modeShell_pos.le (by decide : 4 ≠ 0)).mp
    rw [(real b).2.2.1]
    exact (scale_strip hc hr.1 band hu real b).1.trans_lt bound
  exact ⟨hs,comparison_probe hs,fixedTest_period (collar_admissible hs) b,comparison_pair hs,
    fun s _ hx => comparison_outer hs s hx,fun s _ hx => comparison_inner hs s hx⟩

end Ricci5.Kummer.Forms.IndependentMarking
