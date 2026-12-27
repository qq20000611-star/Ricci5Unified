import Ricci5.KummerOrbitSourceBilinear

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

def zoomSeed (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) (r t : ℝ) (A : Mat) (j : Fin 3) :=
  M.balancedData A originTriple.val j ∘ i.chart.symm ∘ zoom o r t

theorem seed_decomposition (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (a : SmoothPotentialTriple)
    (A : Mat) (j : Fin 3) {x : C2} (hx : x ∈ M.zoomDomain i o r t) :
    M.zoomSeed i o r t A j x =
      M.balancedData A a.val j (i.chart.symm (zoom o r t x)) +
        chartNonlinear i A j (chartTriple i o r t a x) := by
  let y := i.chart.symm (zoom o r t x)
  let D := chartTriple i o r t a x
  let W := crossRow j D D
  have h (k) : M.quadraticRows a.val y j k = W k / (2*Complex.normSq i.areaCoefficient) :=
    M.scaled_quadratic i o hr ht a hx j k
  change A⁻¹ *ᵥ M.gramForcing A originTriple.val y j =
    A⁻¹ *ᵥ M.gramForcing A a.val y j + (4 * Complex.normSq i.areaCoefficient)⁻¹ • (A⁻¹ *ᵥ W)
  rw [←Matrix.mulVec_smul,←Matrix.mulVec_add]
  congr 1
  funext k
  simp only [gramForcing,M.origin_quadratic,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.zero_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h]
  ring

theorem chartTriple_smooth {i : ChartIndex} {o : C2} {r t : ℝ}
    (a : SmoothPotentialTriple) {x : C2} (h : zoom o r t x ∈ i.domain) :
    ContDiffAt ℝ ∞ (chartTriple i o r t a) x :=
  contDiffAt_pi.mpr fun j => (scaledExact_regular (a.property j) h).1

theorem chartNonlinear_smooth (i : ChartIndex) (A : Mat) (j : Fin 3) :
    ContDiff ℝ ∞ (chartNonlinear i A j) := by
  exact (chartCorrection i A).contDiff.comp ((crossRow j).contDiff.clm_apply contDiff_id)

theorem SolvesBalanceStep.seed_germ {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (j : Fin 3) {x : C2} (hx : x ∈ M.zoomDomain i o r t) :
    M.zoomSeed i o r t A j =ᶠ[𝓝 x] (fun z =>
      M.scaledRows i o r t z (scaledExact i o r t (b.val j) z)) +
        chartNonlinear i A j ∘ chartTriple i o r t a := by
  filter_upwards [(M.zoomDomain_open i o r t).mem_nhds hx] with z hz
  have e := eq.scaled_eq i o hr ht j hz
  simp only [Function.comp_apply] at e
  rw [Pi.add_apply,e]
  exact M.seed_decomposition i o hr ht a A j hz

theorem SolvesBalanceStep.seed_smooth {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (j : Fin 3) {x : C2} (hx : x ∈ M.zoomDomain i o r t) :
    ContDiffAt ℝ ∞ (M.zoomSeed i o r t A j) x := by
  have d : zoom o r t x ∈ i.domain := i.chart_target ▸ hx.1
  exact (((M.scaledRows_smooth i o r t x).clm_apply
      (scaledExact_regular (b.property j) d).1).add
    ((chartNonlinear_smooth i A j).contDiffAt.comp x (chartTriple_smooth a d))).congr_of_eventuallyEq
      (eq.seed_germ i o hr ht j hx)

theorem SolvesBalanceStep.differentiated {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    {p : Labels} (hn : A * intersection p * Aᵀ = 1)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (j : Fin 3) {x : C2} (hx : x ∈ M.zoomDomain i o r t) (v : C2) :
    let B := chartTriple i o r t a
    let Z := scaledExact i o r t (b.val j)
    rowCost (M.scaledRows i o r t) Z v x ≤
      2 * ‖fderiv ℝ (M.zoomSeed i o r t A j) x v‖^2 +
      2 * crossBound^2 * ‖B x‖^2 * ‖fderiv ℝ B x v‖^2 + ‖Z x‖^2 := by
  intro B Z
  have d : zoom o r t x ∈ i.domain := i.chart_target ▸ hx.1
  have db : DifferentiableAt ℝ B x := (chartTriple_smooth a d).differentiableAt (by simp)
  have ds := (eq.seed_smooth i o hr ht j hx).differentiableAt (by simp)
  have dn := ((chartNonlinear_smooth i A j).differentiable (by simp) _).comp x db
  let N := chartNonlinear i A j ∘ B
  let S := M.zoomSeed i o r t A j
  have germ : (fun z => M.scaledRows i o r t z (Z z)) =ᶠ[𝓝 x] S - N := by
    filter_upwards [eq.seed_germ i o hr ht j hx] with y hy
    exact (eq_sub_iff_add_eq.mpr hy.symm)
  unfold rowCost
  rw [germ.fderiv_eq,fderiv_sub ds dn,_root_.sub_apply]
  refine add_le_add ?_ le_rfl
  have l : ‖fderiv ℝ N x v‖ ≤ crossBound * ‖B x‖ * ‖fderiv ℝ B x v‖ :=
    nonlinear_deriv_le hn j db v
  have h := pow_le_pow_left₀ (norm_nonneg _) l 2
  have e := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (fderiv ℝ S x v) (fderiv ℝ N x v)) 2
  change _ ≤ 2 * ‖fderiv ℝ S x v‖^2 + _
  nlinarith only [h,e,sq_nonneg (‖fderiv ℝ S x v‖ - ‖fderiv ℝ N x v‖)]

end Ricci5.Kummer.Forms.IndependentMarking
