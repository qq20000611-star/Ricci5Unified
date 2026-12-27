import Ricci5.KummerCoulombSolve

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Scalar equation with prescribed source and agreement with the classical divergence. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def WeakScalar (M : IndependentMarking) (g : GaugeMetric) (a : RealCovector)
    (f : Resolved → ℝ) (c : ℝ) : Prop :=
  ∀ r : Probe, Integrable (fluxTest M.atlas r.val (M.dualFlux g a)) flatMeasure ∧
    (∫ y, fluxTest M.atlas r.val (M.dualFlux g a) y ∂flatMeasure) =
    ∫ y, r.val y * ((f y - c) * M.volumeFactor y) ∂flatMeasure

theorem weak_scalar_zero (M : IndependentMarking) (g : GaugeMetric) (a : RealCovector) :
    M.WeakScalar g a 0 0 ↔ M.WeakCoulomb g a := by
  simp [WeakScalar,WeakCoulomb]

theorem weak_scalar_classical (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a : RealCovector} (ha : SmoothCovector a)
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) (c : ℝ) :
    M.WeakScalar g a f c ↔ M.ScalarEquation (M.dualFlux g a) f c := by
  let V := M.dualFlux g a
  let D := flatDivergence M.atlas V
  let d := fun y => (f y - c) * M.volumeFactor y
  have hv : SmoothFlux V := M.dualFlux_smooth h g ha
  have hd : IsFlatDivergence V D := flatDivergence_spec M.atlas hv
  have hD : ScalarSmoothOnK3 D := flatDivergence_smooth M.atlas hv
  have hs : ScalarSmoothOnK3 d := (hf.sub contMDiff_const).mul (M.volumeFactor_smooth h)
  have eq : M.ScalarEquation V f c ↔ D + d = 0 := by
    constructor
    · intro sc
      funext y
      change D y + (f y - c) * M.volumeFactor y = 0
      rw [hd (M.atlas.frame y),←sc (M.atlas.frame y)]
      ring
    · intro z y F
      rw [←hd F]
      have e : D y + (f y - c) * M.volumeFactor y = 0 := congrFun z y
      linear_combination -e
  rw [show M.dualFlux g a = V from rfl,eq]
  constructor
  · intro w
    let r : Probe := ⟨D+d,hD.add hs⟩
    have e := (w r).2
    change (∫ y, fluxTest M.atlas r.val V y ∂flatMeasure) = ∫ y, r.val y * d y ∂flatMeasure at e
    rw [flux_integration_by_parts M.atlas hv hd r.property] at e
    have integ {q : Resolved → ℝ} (hq : ScalarSmoothOnK3 q) :
        Integrable (fun y => r.val y * q y) flatMeasure :=
      (r.property.continuous.mul hq.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have z : (∫ y, r.val y * r.val y ∂flatMeasure) = 0 := by
      change (∫ y, r.val y * (D y + d y) ∂flatMeasure) = 0
      simp only [mul_add]
      rw [integral_add (integ hD) (integ hs),←e,add_neg_cancel]
    have ae := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (r.val y))
      (integ r.property)).mp z
    funext y
    exact mul_self_eq_zero.mp (congrFun (Measure.eq_of_ae_eq ae
      (r.property.continuous.mul r.property.continuous) continuous_const) y)
  · intro z r
    have ce := divergence_continuous (cutFlux_smooth hv r.property)
      (cutFlux_product M.atlas hv hd r.property)
    have cf : Continuous (fluxTest M.atlas r.val V) := by
      rw [show fluxTest M.atlas r.val V =
        fun y => weightedDiv M.atlas r.val V D y - r.val y * D y by funext y; simp [weightedDiv]]
      exact ce.sub (r.property.continuous.mul hD.continuous)
    refine ⟨cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),?_⟩
    change (∫ y, fluxTest M.atlas r.val V y ∂flatMeasure) = ∫ y, r.val y * d y ∂flatMeasure
    rw [flux_integration_by_parts M.atlas hv hd r.property,eq_neg_of_add_eq_zero_left z]
    simp only [Pi.neg_apply,mul_neg,integral_neg,neg_neg]

theorem weak_scalar_coeff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {g : GaugeMetric} {a : RealCovector}
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {c : ℝ} (w : M.WeakScalar g a f c) :
    c = M.scalarCoeff f := by
  have hi : Integrable (fun y => f y * M.volumeFactor y) flatMeasure :=
    (hf.continuous.mul (M.volumeFactor_smooth h).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (M.scalar_unique h hp hi c).mp
  have e := (w ⟨fun _ => 1,contMDiff_const⟩).2.symm
  simpa [fluxTest,inCoordinates,Function.comp_def] using e

theorem weak_scalar_fix (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric) {a : RealCovector}
    (hc : M.WeakCoulomb g a) {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) :
    ∃ r : Probe, M.WeakScalar g (a - scalarDifferential M.atlas r.val) f (M.scalarCoeff f) := by
  let d := fun y => (f y - M.scalarCoeff f) * M.volumeFactor y
  have hs : ScalarSmoothOnK3 d := (hf.sub contMDiff_const).mul (M.volumeFactor_smooth h)
  have hi : Integrable (fun y => f y * M.volumeFactor y) flatMeasure :=
    (hf.continuous.mul (M.volumeFactor_smooth h).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have z : (∫ y, d y ∂flatMeasure) = 0 := (M.scalar_unique h hp hi _).mpr rfl
  obtain ⟨u,du⟩ := M.solve_dual_flux h g hs z
  let j : Probe := ⟨u,u.contMDiff⟩
  let V := M.dualFlux g (scalarDifferential M.atlas j.val)
  have hv : SmoothFlux V := M.dualFlux_smooth h g (scalarDifferential_smooth _ j.property)
  refine ⟨j,?_⟩
  intro r
  have iv : Integrable (fluxTest M.atlas r.val V) flatMeasure :=
    (M.gaugeB_cont h g r j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : fluxTest M.atlas r.val (M.dualFlux g (a - scalarDifferential M.atlas j.val)) =
      fun y => fluxTest M.atlas r.val (M.dualFlux g a) y - fluxTest M.atlas r.val V y := by
    rw [M.dualFlux_sub]
    funext y
    simp only [fluxTest,Pi.sub_apply,map_sub,V]
  rw [e]
  refine ⟨(hc r).1.sub iv,?_⟩
  rw [integral_sub (hc r).1 iv,(hc r).2,flux_integration_by_parts M.atlas hv du r.property,
    zero_sub,neg_neg]

end Ricci5.Kummer.Forms.IndependentMarking
