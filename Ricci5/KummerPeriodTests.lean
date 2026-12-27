import Ricci5.KummerPeriodProjection

/-! Transfer the identity of marked classes to the three geometric
tests via an arbitrary bilinear realization. Harmonic representatives
and their tensor contraction can be inserted here once constructed. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

def testMatrix (c : ℝ) (u : Coeff) := (c*delta u) • frame u

theorem test_invertible {u : Coeff} {c : ℝ} (hc : c≠0) (h : 0<delta u) :
    (testMatrix c u).det≠0 := by
  rw [testMatrix,det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hc h.ne')) (frame_det h)

namespace Marking
variable (m : Marking B) {u : Coeff} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : B →ₗ[ℝ] B →ₗ[ℝ] H)

def periodTests (c : ℝ) (u : Coeff) (i : Fin 3) :=
  J (m.plane u i)
    (c • m.total - ∑ j, (m.Q (c • m.total) (m.plane u j)) • m.e j)

def unitTests (u : Coeff) (i : Fin 3) := J (m.basis u i) (m.normal u)

theorem recombination (h : 0<delta u) (c : ℝ) :
    m.periodTests J c u=recombine (testMatrix c u) (m.unitTests J u) := by
  funext i
  rw [periodTests,m.exact_test h,←m.from_basis h i,recombine]
  change _=∑ j,testMatrix c u i j • m.unitTests J u j
  simp only [mix,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    testMatrix,Matrix.smul_apply,smul_eq_mul,unitTests,Fin.sum_univ_three] <;> module

theorem moment_equivalence (h : 0<delta u) {c : ℝ} (hc : c≠0) (w : H) :
    testMap (m.periodTests J c u) w=0 ↔ testMap (m.unitTests J u) w=0 := by
  rw [m.recombination J h,test_basis_zero (test_invertible hc h)]

end Marking

end Ricci5.PeriodMoments.KummerGraph
