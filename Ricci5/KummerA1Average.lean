import Ricci5.KummerA1Sample

/-! # Smooth preterminal averages with prescribed trace -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


def avg (u K F : Scalar) : Scalar := fun z => ∫ w in brick, K w * F (sample u z w)
def weightNorm (K : Scalar) := ∫ w in brick, |K w|

theorem weightNorm_nn (K : Scalar) : 0 ≤ weightNorm K :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem Weight.bound (k : Weight K) {g : Y → ℝ} {C : ℝ} (p : ∀ w ∈ brick, |g w| ≤ C) :
    |∫ w in brick, K w * g w| ≤ weightNorm K * C := by
  rw [weightNorm,←integral_mul_const,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (k.integrable.abs.mul_const C)
  filter_upwards [ae_restrict_mem brick_meas] with w j
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (p w j) (abs_nonneg _)

theorem Scale.sampleSmooth (v : Scale u) : ContDiff ℝ ∞ (Function.uncurry (sample u)) :=
  (contDiff_fst.fst.sub (((v.smooth.comp contDiff_fst).pow 2).mul contDiff_snd.fst)).prodMk
    ((((sp_smooth 0).comp contDiff_fst).sub
      ((v.smooth.comp contDiff_fst).mul ((sp_smooth 0).comp contDiff_snd))).smul (contDiff_const (c:=e 0)))

theorem Sampling.joint (s : Sampling D D' u) (f : Smooth D' F) :
    Joint D brick (fun z w => F (sample u z w)) :=
  fun z j w h => (f _ (s.maps z j w h)).comp (z,w) s.toScale.sampleSmooth.contDiffAt

theorem Sampling.section (s : Sampling D D' u) (f : Smooth D' F) (j : z ∈ D) :
    Smooth brick (fun w => F (sample u z w)) := fun _ h => (s.joint f).sectionRight j h

theorem Sampling.weighted (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F) :
    Joint D brick (fun z w => K w * F (sample u z w)) :=
  (joint_right k.smooth _ _).prod (s.joint f)

theorem Sampling.integrable (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (j : z ∈ D) : IntegrableOn (fun w => K w * F (sample u z w)) brick volume :=
  (s.weighted k f).integrable brick_compact j

theorem Sampling.smoothAvg [OpenD D] (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F) :
    Smooth D (avg u K F) := (s.weighted k f).realSmooth brick_compact

theorem avg_zero (h : u z = 0) (K F : Scalar) :
    avg u K F z = (∫ w in brick, K w) * F (axis z) := by
  simp only [avg,sample_zero h,integral_mul_const]

theorem Scale.trace (v : Scale u) (F : Scalar) (z : Y) :
    avg u moll F (axis z) = F (axis z) := by
  rw [avg_zero (v.onAxis z),axis_idem,moll_one,one_mul]

end Ricci5.Kummer.AxisChart
