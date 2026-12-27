import Ricci5.EguchiHansonCutModeEstimate
import Ricci5.EguchiHansonMaterialShells

/-! The radial computation in the material coordinates of the three
tests. The dual density includes the factor a⁻⁴. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}

open AngularForms.RadialTest

def cutResidue (a R : ℝ) (i : Fin 3) (y : OpenChart) :=
  errorFactor a R (distanceR a y) • modeField a i y

theorem residue_lich (ha : 0<a) (R : ℝ) (i : Fin 3) (y : OpenChart) :
    adaptedEntries y.val.2.2.2 (cutResidue a R i y)=
      tensorLichnerowicz a
        (fun x => (innerTest a R).val (x 0) • (a^2 • tensorMode a (signedAxis i) x))
        (point a y.val.1 y.val.2) := by
  have h := normalized_lich ha (point_chart ha y.property) (signedAxis i) R
  refine Eq.trans ?_ h.symm
  rw [cutResidue,adapted_smul]
  exact congrArg (_ • ·) (projected_mode a (point a y.val.1 y.val.2) i)

def dualResidue (a R : ℝ) (i : Fin 3) (y : OpenChart) := (a^4)⁻¹ • cutResidue a R i y

theorem dual_size (ha : 0<a) (R : ℝ) (i : Fin 3) (y : OpenChart) :
    ‖dualResidue a R i y‖=2*|errorFactor a R (distanceR a y)|/(distanceR a y)^4 := by
  rw [dualResidue,cutResidue,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<(a^4)⁻¹),mode_size]
  have r := ha.trans (distanceR_gt ha y)
  field_simp

theorem dual_uniform : ∃ C : ℝ, 0≤C ∧
    ∀ (a R : ℝ), 0<a → 0<R → ∀ i y, ‖dualResidue a R i y‖≤C/R^6 := by
  obtain ⟨C,c,u⟩ := RadialTest.uniform
  refine ⟨32*C,by positivity,fun a R ha hR i y => ?_⟩
  rw [dual_size ha]
  by_cases h : distanceR a y∈Icc (R/2) R
  · have b := mul_le_mul_of_nonneg_left (u a R _ ha (distanceR_gt ha y) hR) (by norm_num : (0:ℝ)≤2)
    apply (div_le_div₀ (by positivity : (0:ℝ)≤2*(C/R^2)) b (by positivity : 0<(R/2)^4)
      (pow_le_pow_left₀ (by positivity) h.1 4)).trans_eq
    field_simp
    <;> ring
  · rw [off hR h,abs_zero,mul_zero,zero_div]
    positivity

theorem dual_support (ha : 0<a) {R : ℝ} (sep : 2*a≤R) :
    ∃ j : ℕ, ∀ i y, y∉ringSet a j ∪ ringSet a (j+1) → dualResidue a R i y=0 := by
  obtain ⟨j,h⟩ := dyadic_cover ha sep
  refine ⟨j,fun i y m => ?_⟩
  have k : distanceR a y ∉ Icc (R/2) R := fun l => m (h _ l)
  rw [dualResidue,cutResidue,off (by linarith : 0<R) k,zero_smul,smul_zero]

end ShellTests

end Ricci5.EguchiHanson.Link
