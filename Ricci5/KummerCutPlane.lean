import Ricci5.KummerGaugeCutCost
import Ricci5.KummerCriticalBalance

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Compare the two projections separately, using nullity of the decomposable boundary form. -/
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

theorem constant_cut_data (M : IndependentMarking) (hb : SmoothCovector b)
    (t : ℝ) (y : Resolved) :
    let c := cutCov (fun _ => t) b
    let F := M.atlas.frame y
    exactTest c F.index F.parameter.val = t • exactTest b F.index F.parameter.val ∧
    M.pairedDerivative c y = t • M.pairedDerivative b y ∧
    M.negativeEnergy c y = t^2 * M.negativeEnergy b y := by
  intro c F
  have d : exactTest c F.index F.parameter.val = t • exactTest b F.index F.parameter.val := by
    have dz : fderiv ℝ (inCoordinates F (fun _ => t)) F.parameter.val = 0 := by
      simp [inCoordinates,comp_def]
    have zs (v : C2 →L[ℝ] ℝ) : simpleTwo 0 v = 0 := by
      ext w
      have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
      rw [hw,simpleTwo_eval]
      simp
    unfold c exactTest
    rw [dOne_cut b hb (f:=fun _ => t) contMDiff_const F,dz,zs,add_zero]
  have e : M.pairedDerivative c y = t • M.pairedDerivative b y := by
    change M.pairRows F.index F.parameter.val (exactTest c F.index F.parameter.val) = _
    rw [d,map_smul]
    rfl
  refine ⟨d,e,?_⟩
  have n : M.negativePart c y = t • M.negativePart b y := by
    unfold exactTest at d
    unfold F at d
    simp only [negativePart,positivePart,planeCoeff,d,e,Matrix.mulVec_smul,map_smul,smul_sub]
  have sq (B : Two) : formPf (t • B) = t^2 * formPf B := by
    simp only [formPf,pf,ContinuousAlternatingMap.smul_apply]
    ring
  rw [negativeEnergy,negativeEnergy,n,sq,←mul_div_assoc,mul_neg]

theorem cut_plane_comparison (h : M.Realizes p s)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) (y : Resolved)
    {ε : ℝ} (he : |(M.wedgeDensity y).det-1| ≤ ε) (hs : ε ≤ 1/2) :
    f y * f y * M.negativeEnergy b y ≤
      2 * M.negativeEnergy (cutCov f b) y + 2*(1+2*ε)*M.cutCost f b y := by
  let F := M.atlas.frame y
  let a := cutCov (fun _ => f y) b
  let c := cutCov f b
  have ha : SmoothCovector a := cutCov_smooth contMDiff_const hb
  have hc : SmoothCovector c := cutCov_smooth hf hb
  obtain ⟨d,e,n⟩ := M.constant_cut_data hb (f y) y
  have z : M.exactSquare (a-c) y = 0 := by
    have q := exactTest_sub_frame ha hc F
    unfold exactTest at q d
    rw [M.exactSquare_frame (smoothCovector_sub ha hc) F (M.atlas.frame_active y),q,d,
      dOne_cut b hb hf F,sub_add_cancel_left]
    have neg (B : Two) : formPf (-B) = formPf B := by
      simp only [formPf,pf,ContinuousAlternatingMap.neg_apply]
      ring
    rw [neg,simpleTwo_null,zero_div]
  have row : M.rowEnergy (a-c) y = M.cutCost f b y := by
    have eq : M.pairedDerivative (a-c) y = - M.cutRows f b y := by
      rw [M.pairedDerivative_sub ha hc,Pi.sub_apply,e,cutRows,neg_sub]
    rw [rowEnergy,eq,neg_dotProduct,dotProduct_neg,neg_neg]
    rfl
  have bnd := (M.energy_window h (a-c) y he hs).2
  rw [row] at bnd
  have eq := M.energy_split h (smoothCovector_sub ha hc) y
  have tri := M.negative_triangle h hc ha y
  rw [n] at tri
  unfold c at tri eq bnd z
  linarith only [bnd,eq,tri,z]

end Ricci5.Kummer.Forms.IndependentMarking
