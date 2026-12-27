import Ricci5.KummerA1RotationNorm

/-! # Exact size of the first-jet gap and its rate at the terminal time -/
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
open scoped Matrix.Norms.Frobenius

def gap (Z : Scalar) (A : MF N) (z : Y) :=
  mat (W₁ Z A) (axis z) - mat (W₁ Z A) (center z)

def gapSize (Z : Scalar) (A : MF N) (z : Y) := ‖gap Z A z‖

theorem FirstData.gap_size (h : FirstData (cyl S 0 L) (skewMetric a ε) Z A)
    (e : z ∈ cyl S 0 L) :
    gapSize Z A z = |sp 0 z * (ε/2*(1+a/2))| * ‖wheel‖ * seconds (a/2) z := by
  have k : 0 ≤ seconds (a/2) z := Real.rpow_nonneg (neg_nonneg.mpr e.1.2.le) _
  rw [gapSize,gap,h.jet_difference e,norm_smul,frob_rotation _ _ (h.orthogonal (center_in e)),
    Real.norm_eq_abs,←mul_assoc,abs_mul,abs_of_nonneg k]
  ring

theorem FirstData.exact_rate (h : FirstData (cyl S 0 L) (skewMetric a ε) Z A)
    (p : Fraction a) (v : 0 < ε) (u : 0 < L) :
    ∃ C, 0 < C ∧ ∀ t ∈ Ioo S 0, gapSize Z A (pin t (L/2)) = C * (-t)^(a/2) := by
  have m := p.pos
  have n := norm_pos_iff.mpr wheel_ne
  refine ⟨|L/2 * (ε/2*(1+a/2))| * ‖wheel‖,by positivity,fun t l => ?_⟩
  have e : pin t (L/2) ∈ cyl S 0 L := pin_in l (by rw [abs_of_pos (by positivity)]; linarith)
  rw [h.gap_size e]
  simp [sp,pin,axisPt,AxisHeat.e,seconds]

end Sharp

end Ricci5.Kummer.AxisChart
