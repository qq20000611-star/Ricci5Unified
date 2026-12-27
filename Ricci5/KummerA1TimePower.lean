import Ricci5.KummerA1MixedGerm

/-! # Derivatives of powers of the remaining time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

def seconds (d : ℝ) (z : Y) := (-z.1)^d

theorem seconds_smooth (d : ℝ) : Smooth past (seconds d) := by
  intro z e
  exact (Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr (show z.1 < 0 from e)).ne').comp z
    contDiffAt_fst.neg

theorem seconds_width (d : ℝ) (e : z ∈ past) : width z^d = seconds (d/2) z := by
  rw [width,Real.sqrt_eq_rpow,←Real.rpow_mul (neg_nonneg.mpr (le_of_lt e)),
    show (1:ℝ)/2*d=d/2 by ring,seconds]

theorem seconds_space (d : ℝ) (e : z ∈ past) (b : Ix) : X b (seconds d) z = 0 := by
  apply (seconds_smooth d).read _ e
  simpa [seconds,line,dir] using hasDerivAt_const (0:ℝ) (seconds d z)

theorem seconds_time (d : ℝ) (e : z ∈ past) :
    Dt (seconds d) z = -d * seconds (d-1) z := by
  apply (seconds_smooth d).read _ e
  have v := ((hasDerivAt_id' (0:ℝ)).const_add z.1).neg
  have u : -(z.1 + (0:ℝ)) ≠ 0 := by simpa using neg_ne_zero.mpr (ne_of_lt (show z.1<0 from e))
  simpa [seconds,line,dir,mul_assoc] using v.rpow_const (p:=d) (Or.inl u)

def spin (a ε : ℝ) := scaledField (-(ε/2)) (seconds (1+a/2))

theorem spin_smooth (a ε : ℝ) : Smooth past (spin a ε) :=
  (Smooth.const _ _).mul (seconds_smooth _)

theorem spin_space (a ε : ℝ) (e : z ∈ past) : X 0 (spin a ε) z = 0 := by
  unfold X spin scaledField
  rw [(seconds_smooth _).pscale _ _ e]
  exact (congrArg (-(ε/2) * ·) (seconds_space _ e 0)).trans (mul_zero _)

theorem spin_time (a ε : ℝ) (e : z ∈ past) :
    Dt (spin a ε) z = ε/2*(1+a/2)*seconds (a/2) z := by
  unfold spin scaledField
  rw [show Dt (fun y => -(ε/2) * seconds (1+a/2) y) z =
    -(ε/2)*Dt (seconds (1+a/2)) z from (seconds_smooth _).pscale _ _ e,
    seconds_time _ e,add_sub_cancel_left]
  ring

end Sharp

end Ricci5.Kummer.AxisChart
