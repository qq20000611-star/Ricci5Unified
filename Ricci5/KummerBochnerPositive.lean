import Ricci5.KummerBochnerDual

/-! # Positivity and nonsingularity of the heat-coordinate symbol -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Matrix

theorem pos_inv (p : Positive (mat a)) : invertible a := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v e
  by_contra h
  have w := p.2 (u-v) (sub_ne_zero.mpr h)
  simp [Kummer.AxisChart.form,mulVec_sub,e] at w

theorem pos_symbol (p : pos q z) : Positive (mat (symbol q z)) := p

theorem positive_gram (p : Positive (mat a)) {D : Square} (e : invertible D) :
    Positive (mat (raise D a)) := by
  rw [mat_raise]
  constructor
  · have s : (mat D * mat a * (mat D)ᵀ)ᵀ = mat D * mat a * (mat D)ᵀ := by
      rw [transpose_mul,transpose_mul,transpose_transpose,mat_sym (a:=a) p.1,mul_assoc]
    exact fun i j => congrArg (fun R : Mat => R j i) s
  intro v h
  have c : (mat D)ᵀ *ᵥ v ≠ 0 := by
    intro r
    exact h (mulVec_injective_iff_isUnit.mpr ((isUnit_transpose _).mpr e)
      (r.trans (mulVec_zero _).symm))
  have j := p.2 _ c
  rw [Kummer.AxisChart.form,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose]
  exact j

theorem form_axis (a : Square) (p r : Row) :
    Kummer.AxisChart.form (mat a) p r = form a p r := by
  rw [Kummer.AxisChart.form_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mat_apply]; ring

end Ricci5.Bochner
