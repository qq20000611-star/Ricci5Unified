import Ricci5.KummerA1Axis
import Ricci5.KummerA1IntegralRules
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The radial segment in the one-dimensional fixed set -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


def pin (t b : ℝ) : Y := (t,axisPt b)
def runAxis (z : Y) (s : ℝ) := pin z.1 (sp 0 z*s)
def center (z : Y) := pin z.1 0
def unitSeg := Icc (0:ℝ) 1

@[simp] theorem pin_time (t b : ℝ) : (pin t b).1 = t := rfl
@[simp] theorem pin_sp (t b : ℝ) : sp 0 (pin t b) = b := by simp [pin,sp,axisPt,e]
@[simp] theorem pin_axis (t b : ℝ) : axis (pin t b) = pin t b := by simp [axis,pin,axisPt,e]
@[simp] theorem run_one (z : Y) : runAxis z 1 = axis z := by simp [runAxis,pin,axis,sp]
@[simp] theorem run_zero (z : Y) : runAxis z 0 = center z := by simp [center,runAxis]

theorem pin_mem : pin t b ∈ cyl S T R ↔ t ∈ Ioo S T ∧ |b| < R := by
  simp [cyl_mem,pin,and_assoc]
theorem pin_in (j : t ∈ Ioo S T) (u : |b| < R) : pin t b ∈ cyl S T R :=
  pin_mem.mpr ⟨j,u⟩
theorem positive_radius (x : z ∈ cyl S T R) : 0 < R := (norm_nonneg _).trans_lt (cyl_norm x)
theorem center_in (x : z ∈ cyl S T R) : center z ∈ cyl S T R :=
  pin_in x.1 (by simpa using positive_radius x)
theorem run_in (x : z ∈ cyl S T R) (j : t ∈ unitSeg) : runAxis z t ∈ cyl S T R := by
  refine pin_in x.1 ?_
  rw [abs_mul,abs_of_nonneg j.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) j.2).trans_lt (sp_lt x 0)

theorem run_near (x : Near z y h) (j : t ∈ unitSeg) :
    Near (runAxis z t) (runAxis y t) h := by
  refine ⟨?_,x.time⟩
  change ‖axisPt (sp 0 y*t)-axisPt (sp 0 z*t)‖ ≤ _
  rw [←axis_sub,axis_norm,←sub_mul,abs_mul,abs_of_nonneg j.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) j.2).trans ((coord_le (y.2-z.2) 0).trans x.space)

theorem run_smooth : ContDiff ℝ ∞ (Function.uncurry runAxis) :=
  contDiff_fst.fst.prodMk ((((sp_smooth 0).comp contDiff_fst).mul contDiff_snd).smul
    (contDiff_const (c:=e 0)))

theorem Smooth.run (f : Smooth (cyl S T R) F) :
    Joint (cyl S T R) unitSeg (fun z u => F (runAxis z u)) :=
  fun z x t j => (f _ (run_in x j)).comp (z,t) run_smooth.contDiffAt

theorem pin_line (t b : ℝ) (s : ℝ) :
    line (pin t b) (dir (some 0)) s = pin t (b+s) := by simp [pin,space_line,axisPt,add_smul]

end Ricci5.Kummer.AxisChart
