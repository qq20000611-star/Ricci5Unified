import Ricci5.KummerCoreArithmetic
import Ricci5.KummerPrescribedCritical

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! On the inner region the cutoff differential is exactly a logarithmic radial covector. -/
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

def logFourth (a : ℝ) {y : Resolved} (F : SurfaceFrame y) : C2 →L[ℝ] ℝ :=
  (fourth a y)⁻¹ • fderiv ℝ (inCoordinates F (fourth a)) F.parameter.val

theorem inner_cut_derivative :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ {y : Resolved}, fourth (R^8) y < R^4 →
      ∀ F : SurfaceFrame y, fderiv ℝ (inCoordinates F (criticalCut R)) F.parameter.val =
        (-(3/16:ℝ) * criticalCut R y) • logFourth (R^8) F := by
  let S := (coreRadius/4)^2
  have fit : 2*S < (coreRadius/2)^2 := by unfold S; core_bound
  obtain ⟨l,_,lp,_,bounds⟩ := outer_fourth_bounds (S:=S) (by unfold S; core_bound)
  have ct : Continuous (fun R : ℝ => R^4) := continuous_id.pow 4
  have ev : ∀ᶠ R in 𝓝 (0:ℝ), R^4 < l :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa using lp)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro R hr y hy F
  obtain ⟨rl,ru⟩ := lt_min_iff.mp hr.2
  have small : R^4 < l := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact rl))
  have ap := pow_pos hr.1 8
  have core : y ∉ exterior S :=
    fun h => (hy.trans small).not_ge (bounds ap.le (pow_le_one₀ hr.1.le ru.le) y h).1
  let x := F.parameter.val
  let H := inCoordinates F (fourth (R^8))
  have eq : H x = fourth (R^8) y := by simp [H,x,inCoordinates,frame_inverse_parameter]
  have sm : ContDiffAt ℝ ∞ H x := by
    have df := (realChart_symm_smooth F).contMDiffAt
      (F.chart.open_target.mem_nhds (frame_parameter_mem_target F))
    have hz := fourth_smooth_inside fit (R^8) core
    rw [← frame_inverse_parameter F] at hz
    exact (hz.comp x df).contDiffAt
  have ne : H x ≠ 0 := eq.trans_ne (fourth_pos ap y).ne'
  have germ : inCoordinates F (criticalCut R) =ᶠ[𝓝 x] fun z => H z ^ (-(3/16):ℝ) := by
    filter_upwards [sm.continuousAt.eventually_lt continuousAt_const (eq.trans_lt hy)] with z hz
    change Radial.cutoff (H z / R^4) * H z ^ (-(3/16):ℝ) = _
    rw [Radial.cutoff_inner ((div_le_one (pow_pos hr.1 4)).mpr hz.le),one_mul]
  have der := ((sm.differentiableAt (by simp)).hasFDerivAt.rpow_const
    (p:=(-(3/16):ℝ)) (Or.inl ne)).fderiv
  rw [germ.fderiv_eq,der,eq,logFourth,smul_smul,criticalCut,Radial.cutoff_inner
    ((div_le_one (pow_pos hr.1 4)).mpr hy.le),one_mul,
    Real.rpow_sub_one (fourth_pos ap y).ne',div_eq_mul_inv,mul_assoc]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
