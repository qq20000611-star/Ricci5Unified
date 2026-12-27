import Ricci5.KummerCutEnergyFlux

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The boundary form is the differential of a cut primitive vanishing at the test point. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {b : RealCovector} {f : Resolved → ℝ}

def cutRows (M : IndependentMarking) (f : Resolved → ℝ) (b : RealCovector) (y : Resolved) :
    Period := M.pairedDerivative (cutCov f b) y - f y • M.pairedDerivative b y

def cutCost (M : IndependentMarking) (f : Resolved → ℝ) (b : RealCovector) (y : Resolved) :=
  M.cutRows f b y ⬝ᵥ M.cutRows f b y

theorem cutRows_symbol (M : IndependentMarking) (g : GaugeMetric)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) (y : Resolved) :
    M.cutRows f b y =
      (M.markedSymbol g (scalarDifferential M.atlas f y) (raisedCovector g b y)).2 := by
  rw [cutRows,M.paired_symbol g hb hf,add_sub_cancel_left]

theorem cutEnergyFlux_sq (h : M.Realizes p s) (det : M.densityClose)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) (y : Resolved) :
    (M.cutEnergyFlux f b y)^2 ≤ 4 * M.cutCost f b y * M.exactEnergy b y := by
  let F := M.atlas.frame y
  let c := cutCov f b - cutCov (fun _ => f y) b
  have hc : SmoothCovector c := smoothCovector_sub (cutCov_smooth hf hb)
    (cutCov_smooth contMDiff_const hb)
  have const : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun _ : Resolved => f y) := contMDiff_const
  have dz : fderiv ℝ (inCoordinates F (fun _ => f y)) F.parameter.val = 0 :=
    by simp [inCoordinates,Function.comp_def]
  have zs (v : C2 →L[ℝ] ℝ) : simpleTwo 0 v = 0 := by
    ext w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw,simpleTwo_eval]
    simp
  have d : exactTest c F.index F.parameter.val =
      simpleTwo (fderiv ℝ (inCoordinates F f) F.parameter.val) (covChart b F.index F.parameter.val) := by
    rw [exactTest_sub_frame (cutCov_smooth hf hb) (cutCov_smooth const hb) F]
    unfold exactTest
    rw [dOne_cut b hb hf F,dOne_cut b hb const F,dz,zs,add_zero,add_sub_cancel_left]
  have z : M.exactSquare c y = 0 := by
    rw [M.exactSquare_frame hc F (M.atlas.frame_active y)]
    unfold exactTest at d
    rw [d,simpleTwo_null,zero_div]
  have rows : M.pairedDerivative c y = M.cutRows f b y := by
    have co : M.pairedDerivative (cutCov (fun _ => f y) b) y = f y • M.pairedDerivative b y := by
      change M.pairRows F.index F.parameter.val
        (dOne (covChart (cutCov (fun _ => f y) b) F.index) F.parameter.val) = _
      rw [dOne_cut b hb const F,dz,zs,add_zero,map_smul]
      rfl
    rw [M.pairedDerivative_sub (cutCov_smooth hf hb) (cutCov_smooth const hb),Pi.sub_apply,co]
    rfl
  have bound : M.exactEnergy c y ≤ 4 * M.cutCost f b y := by
    have eq := M.energy_split h hc y
    have le := (M.energy_window h c y (det y) le_rfl).2
    rw [rowEnergy,rows] at le
    unfold exactEnergy cutCost
    linarith only [z,eq,le]
  have val : M.cutEnergyFlux f b y = M.testMoment c (exactTest b) y := by
    unfold exactTest at d
    unfold testMoment testCoordinate cutEnergyFlux
    dsimp only
    rw [d]
  rw [val]
  exact (M.exact_pair_cauchy h c b y).trans
    (mul_le_mul_of_nonneg_right bound (M.exactEnergy_nonneg h b y))

end Ricci5.Kummer.Forms.IndependentMarking
