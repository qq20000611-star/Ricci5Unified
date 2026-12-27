import Ricci5.KummerShiftEuler

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Pointwise identity for the original cutEnergyFlux evaluated on the Euler chart. The signed Pfaffian cancels the reference area factor. -/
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

theorem cutFlux_in_frame (M : IndependentMarking) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {b : RealCovector} (hb : SmoothCovector b)
    {y : Resolved} (F : SurfaceFrame y) (hit : y ∈ F.index.active M.atlas.S) :
    M.cutEnergyFlux f b y =
      formPfCross (simpleTwo (fderiv ℝ (inCoordinates F f) F.parameter.val)
        (covChart b F.index F.parameter.val)) (exactTest b F.index F.parameter.val) /
        (2*Complex.normSq F.index.areaCoefficient) := by
  have cross (B C : Two) (t : ℝ) :
      formPfCross (t • B+C) B = t * formPfCross B B + formPfCross C B := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply]
    ring
  rw [M.cutEnergyFlux_eq hf hb, exactSquare,
    M.testMoment_frame (cutCov_smooth hf hb) (M.exact_regular hb) F hit,
    M.testMoment_frame hb (M.exact_regular hb) F hit]
  unfold testCoordinate exactTest
  rw [dOne_cut b hb hf F,cross,add_div,mul_div_assoc]
  ring

def angularPairing (a : ℝ) (x : Space4) (i : ChartIndex) (b : RealCovector) :=
  eulerWedge (eulerAxes a x) (covChart b i (eulerPoint a x)) (exactTest b i (eulerPoint a x))

theorem shifted_flux_pullback (M : IndependentMarking) {k A R a : ℝ} (ha : 0 < a)
    (hA : a ≤ A) (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R))
    (l : Tip) (side : Bool) {x : Space4} (hx : x ∈ EguchiHanson.chart a)
    (hy : eulerPoint a x ∈ affineDomain) {b : RealCovector} (hb : SmoothCovector b) :
    ((x 0)^3 * Real.sin (x 1) / 4) *
      M.cutEnergyFlux (shiftedCut k A R) b (chartParam l side ⟨eulerPoint a x,hy⟩) =
    -deriv (trimPower (clipLevel k R) (A^4-a^4)) (x 0) *
      angularPairing a x (.cap l side) b := by
  let i := ChartIndex.cap l side
  let F := i.atParam ⟨eulerPoint a x,hy⟩
  let ξ := fderiv ℝ (inCoordinates F (shiftedCut k A R)) (eulerPoint a x)
  let d := deriv (trimPower (clipLevel k R) (A^4-a^4)) (x 0)
  have ev (j : Fin 4) : ξ (eulerAxes a x j) = d * (Pi.single j (1:ℝ) : Space4) 0 :=
    shifted_euler_differential ha hA sm l side hx hy (Pi.single j 1)
  have e0 : ξ (eulerAxes a x 0) = d := by rw [ev]; simp
  have e1 : ξ (eulerAxes a x 1) = 0 := by rw [ev]; simp
  have e2 : ξ (eulerAxes a x 2) = 0 := by rw [ev]; simp
  have e3 : ξ (eulerAxes a x 3) = 0 := by rw [ev]; simp
  have h := radial_pf_cross ha hx ξ (covChart b i (eulerPoint a x))
    (exactTest b i (eulerPoint a x)) e1 e2 e3
  rw [e0] at h
  have area : Complex.normSq F.index.areaCoefficient = 1/4 := by
    change Complex.normSq (ChartIndex.cap l side).areaCoefficient = _
    cases side <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  change _ * M.cutEnergyFlux (shiftedCut k A R) b (i.param ⟨eulerPoint a x,hy⟩) = _
  rw [M.cutFlux_in_frame sm hb F (mem_univ _),area]
  change _ * (formPfCross (simpleTwo ξ (covChart b i (eulerPoint a x)))
    (exactTest b i (eulerPoint a x)) / (2*(1/4))) =
    -d * eulerWedge (eulerAxes a x) (covChart b i (eulerPoint a x)) (exactTest b i (eulerPoint a x))
  rw [← h]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
