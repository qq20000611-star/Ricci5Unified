import Ricci5.KummerOuterRigidity
import Ricci5.KummerA2UnitCover

/-! # The physical angular variables determine a separated periodic cover -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def normedMap (A : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  A.trans (ContinuousLinearEquiv.smulLeft
    (Units.mk0 ((2 * Real.pi)⁻¹) (by positivity)))

theorem normed_apply (A : E ≃L[ℝ] E) (x : E) :
    normedMap A x = (2 * Real.pi)⁻¹ • A x := rfl

def lattice (A : E ≃L[ℝ] E) := unitPeriods.comap (normedMap A).toLinearEquiv.toLinearMap.toAddMonoidHom

theorem lattice_eq (A : E ≃L[ℝ] E) : (lattice A : Set E) = periods A := by
  ext x
  change normedMap A x ∈ unitPeriods ↔ ∀ i, ∃ k : ℤ, A x i = k * (2 * Real.pi)
  rw [normed_apply]
  change (∀ i, ∃ k : ℤ, ((2*Real.pi)⁻¹ • A x) i = k) ↔ _
  simp only [PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul,div_eq_iff (by positivity : 2 * Real.pi ≠ 0)]

theorem twice_normal (x : E) : (2:ℝ) • normalPart x = x - reflect x := by
  ext i
  by_cases j : i=0 <;> simp [normal_apply,reflectSign,j,two_smul,sub_neg_eq_add]

theorem Aligned.normal (h : Aligned A) (x : E) :
    normalPart (A x) = A (normalPart x) := by
  have k : (2:ℝ) • normalPart (A x) = (2:ℝ) • A (normalPart x) := by
    rw [← map_smul,twice_normal,twice_normal,map_sub,h x]
  exact smul_right_injective E (by norm_num : 2 ≠ (0:ℝ)) k

theorem Aligned.normed (h : Aligned A) : Aligned (normedMap A) := by
  intro x
  rw [normed_apply,normed_apply,h x,← reflection_apply,← reflection_apply,map_smul]

def op (A : E ≃L[ℝ] E) := 1 + ‖A.toContinuousLinearMap‖

theorem op_pos (A : E ≃L[ℝ] E) : 0 < op A := by unfold op; positivity

theorem apply_le (A : E ≃L[ℝ] E) (x : E) : ‖A x‖ ≤ op A * ‖x‖ :=
  (A.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

end Ricci5.Outer
