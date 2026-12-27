import Ricci5.KummerCoreArithmetic
import Ricci5.KummerDiskRegularValue
import Ricci5.KummerCriticalUniform

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A single smooth square-root multiplier equal to the critical power throughout the inner region. -/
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


open FibreWeight MovingDisk
open RealGeometry.GaugeWeight (radius_pow)

def criticalCut (R : ℝ) (y : Resolved) :=
  Radial.cutoff (fourth (R^8) y / R^4) * fourth (R^8) y ^ (-(3/16):ℝ)

theorem fourth_smooth_inside {S : ℝ} (fit : 2*S < (coreRadius/2)^2) (a : ℝ)
    {y : Resolved} (hy : y ∉ exterior S) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) ∞ (fourth a) y := by
  obtain ⟨b,hb⟩ : ∃ b, y ∈ closedCore S b := by
    by_contra! no
    exact hy no
  have hs := hb.1.trans_lt (by norm_num [gateRadius] : gateRadius/2 < gateRadius)
  have hd := (hb.2.trans_lt fit).trans (by core_bound : (coreRadius/2)^2 < coreRadius^2)
  have mem : y ∈ capOpen b := charts_cover_core b y hs hd
  have eq : fourth a =ᶠ[𝓝 y] (fun z => a^4 + capHeight b z) := by
    filter_upwards [(capOpen b).isOpen.mem_nhds mem] with z hz
    have small : radius b (blowdown z) < gateRadius := by
      rcases hz with h|h <;> exact h.1
    rw [fourth,base_near b small.le,capHeight]
  exact (contMDiffAt_const.add (capHeight_smoothAt b mem)).congr_of_eventuallyEq eq

theorem smooth_criticalCut :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (criticalCut R) := by
  let S := (coreRadius/4)^2
  have fit : 2*S < (coreRadius/2)^2 := by unfold S; core_bound
  obtain ⟨l,_,lp,_,bounds⟩ := outer_fourth_bounds (S:=S) (by unfold S; core_bound)
  have ct : Continuous (fun R : ℝ => 2*R^4) := continuous_const.mul (continuous_id.pow 4)
  have ev : ∀ᶠ R in 𝓝 (0:ℝ), 2*R^4 < l :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa using lp)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro R hr y
  obtain ⟨rl,ru⟩ := lt_min_iff.mp hr.2
  have rp' := hr.1
  have small : 2*R^4 < l := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos rp']; exact rl))
  by_cases hy : y ∈ exterior S
  · apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(exterior_open S).mem_nhds hy] with z hz
    have lo := (bounds (pow_pos rp' 8).le (pow_le_one₀ rp'.le ru.le) z hz).1
    rw [criticalCut,Radial.cutoff_outer ((le_div_iff₀ (pow_pos rp' 4)).mpr
      (small.le.trans lo)),zero_mul]
  let F : ℝ → ℝ := fun t => Radial.cutoff (t / R^4) * t ^ (-(3/16):ℝ)
  have sm : ContDiffAt ℝ ∞ F (fourth (R^8) y) := by
    apply ContDiffAt.mul
    · exact Radial.cutoff_smooth.contDiffAt.comp _ (contDiffAt_id.div_const _)
    · exact contDiffAt_id.rpow_const_of_ne (fourth_pos (pow_pos rp' 8) y).ne'
  exact sm.contMDiffAt.comp y (fourth_smooth_inside fit (R^8) hy)

theorem criticalCut_square {R : ℝ} (hr : 0 < R) (y : Resolved) :
    criticalCut R y * criticalCut R y =
      Radial.cutoff (fourth (R^8) y / R^4)^2 * criticalWeight (R^8) y := by
  have ap := pow_pos hr 8
  rw [←sq,criticalCut,mul_pow,criticalWeight,radius_pow ap,
    ←Real.rpow_mul_natCast (fourth_pos ap y).le]
  norm_num

theorem criticalCut_le {R : ℝ} (hr : 0 < R) (y : Resolved) :
    criticalCut R y * criticalCut R y ≤ criticalWeight (R^8) y := by
  rw [criticalCut_square hr]
  exact mul_le_of_le_one_left (criticalWeight_pos (pow_pos hr _) y).le
    (pow_le_one₀ (Radial.cutoff_nonneg _) (Radial.cutoff_le_one _))

theorem criticalCut_remainder {R : ℝ} (hr : 0 < R) (y : Resolved) :
    criticalWeight (R^8) y ≤ criticalCut R y * criticalCut R y + R^(-(3/2):ℝ) := by
  have ap := pow_pos hr 8
  rcases le_or_gt (fourth (R^8) y) (R^4) with small|big
  · rw [criticalCut_square hr,Radial.cutoff_inner ((div_le_one (pow_pos hr _)).mpr small),
      one_pow,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  apply le_add_of_nonneg_of_le (mul_self_nonneg _)
  rw [criticalWeight,radius_pow ap]
  apply (Real.rpow_le_rpow_of_nonpos (pow_pos hr 4) big.le (by norm_num :
    (-(3/2):ℝ)/4 ≤ 0)).trans
  rw [←Real.rpow_natCast_mul hr.le]
  norm_num

end Ricci5.Kummer.Forms.IndependentMarking
