import Ricci5.KummerCriticalRadial

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Exact tangential cost and vanishing of the cut commutator outside the transition region. -/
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


open FibreWeight

def tangentCost (M : IndependentMarking) (a : ℝ) (y : Resolved) (v : C2 →L[ℝ] ℝ) :=
  let F := M.atlas.frame y
  let row := M.pairRows F.index F.parameter.val (simpleTwo (logFourth a F) v)
  row ⬝ᵥ row

theorem tangentCost_radial (M : IndependentMarking) (a : ℝ) (y : Resolved)
    (v : C2 →L[ℝ] ℝ) (t : ℝ) :
    M.tangentCost a y (v + t • logFourth a (M.atlas.frame y)) = M.tangentCost a y v := by
  have alt (ξ : C2 →L[ℝ] ℝ) : simpleTwo ξ (v + t • ξ) = simpleTwo ξ v := by
    ext w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw,simpleTwo_eval,simpleTwo_eval]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  simp only [tangentCost,alt]

theorem cutRows_frame (M : IndependentMarking) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {b : RealCovector} (hb : SmoothCovector b)
    (y : Resolved) :
    let F := M.atlas.frame y
    let x := F.parameter.val
    M.cutRows f b y = M.pairRows F.index x
      (simpleTwo (fderiv ℝ (inCoordinates F f) x) (covChart b F.index x)) := by
  intro F x
  change M.pairRows F.index x (dOne (covChart (cutCov f b) F.index) x) -
    f y • M.pairRows F.index x (dOne (covChart b F.index) x) = _
  rw [dOne_cut b hb hf F,map_add,map_smul,add_sub_cancel_left]

theorem critical_tangent_formula :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (M : IndependentMarking)
      (b : RealCovector), SmoothCovector b → ∀ y,
      let F := M.atlas.frame y
      (fourth (R^8) y < R^4 →
        M.cutCost (criticalCut R) b y = 9/256 * criticalWeight (R^8) y *
          M.tangentCost (R^8) y (covChart b F.index F.parameter.val)) ∧
      (2*R^4 < fourth (R^8) y → M.cutCost (criticalCut R) b y = 0) := by
  obtain ⟨r,rp,der⟩ := inner_cut_derivative
  obtain ⟨t,tp,get⟩ := smooth_criticalCut
  refine ⟨min r t,lt_min rp tp,?_⟩
  intro R hr M b hb y F
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  have hf := get R ⟨hr.1,rt⟩
  have sm (ξ v : C2 →L[ℝ] ℝ) (c : ℝ) : simpleTwo (c • ξ) v = c • simpleTwo ξ v := by
    ext w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw,ContinuousAlternatingMap.smul_apply,simpleTwo_eval,simpleTwo_eval]
    simp only [_root_.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro hy
    have fac : (criticalCut R y)^2 = criticalWeight (R^8) y := by
      rw [sq,criticalCut_square hr.1,Radial.cutoff_inner
        ((div_le_one (pow_pos hr.1 4)).mpr hy.le),one_pow,one_mul]
    rw [cutCost,M.cutRows_frame hf hb y,der R ⟨hr.1,rl⟩ hy F,sm,map_smul,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←fac]
    unfold tangentCost
    dsimp only [F]
    ring
  · intro hy
    have he : criticalCut R =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt
        (fourth_continuous (R^8)).continuousAt hy] with z hz
      rw [criticalCut,Radial.cutoff_outer ((le_div_iff₀ (pow_pos hr.1 4)).mpr hz.le),zero_mul]
    have hsym := F.chart.symm.continuousAt (frame_parameter_mem_target F)
    have tend : Tendsto F.chart.symm (𝓝 F.parameter.val) (𝓝 y) := by
      simpa only [ContinuousAt,frame_inverse_parameter] using hsym
    have e := (he.comp_tendsto tend).fderiv_eq (𝕜:=ℝ)
    have dz : fderiv ℝ (inCoordinates F (criticalCut R)) F.parameter.val = 0 := by
      simpa [inCoordinates,comp_def] using e
    have zs (v : C2 →L[ℝ] ℝ) : simpleTwo 0 v = 0 := by
      simpa using sm 0 v 0
    rw [cutCost,M.cutRows_frame hf hb y,dz,zs,map_zero,zero_dotProduct]

end Ricci5.Kummer.Forms.IndependentMarking
