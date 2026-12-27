import Ricci5.KummerPeriodFrame

/-! The harmonic period basis in an abstract intersection space.
The normalization on the negative component is the one from the
sixteen diagonally embedded exceptional classes. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

def mix (M : PeriodMatrix) (p : Fin 3 → B) (i : Fin 3) := ∑ j,M i j • p j

theorem mix_mul (M N : PeriodMatrix) (p : Fin 3 → B) (i) :
    mix M (mix N p) i=mix (M*N) p i := by
  unfold mix
  simp only [Matrix.mul_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem mix_one (p : Fin 3 → B) (i) : mix (1 : PeriodMatrix) p i=p i := by
  simp [mix,Matrix.one_apply,ite_smul]

namespace Marking
variable (m : Marking B) {u : Coeff}

def basis (u : Coeff) := mix (coframe u) (m.plane u)
def normal (u : Coeff) := (delta u)⁻¹ • m.orthogonal u

theorem mixed_pair (u : Coeff) (M N : PeriodMatrix) (i j) :
    m.Q (mix M (m.plane u) i) (mix N (m.plane u) j)=(M*gram u*Nᵀ) i j := by
  simp only [mix,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    m.plane_gram,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem basis_pair (h : 0<delta u) (i j) :
    m.Q (m.basis u i) (m.basis u j)=(1 : PeriodMatrix) i j := by
  rw [basis,m.mixed_pair,normalized_gram h]

theorem from_basis (h : 0<delta u) (i) : mix (frame u) (m.basis u) i=m.plane u i := by
  rw [basis,mix_mul,frame_coframe h,mix_one]

theorem normal_pair (u : Coeff) (i) : m.Q (m.normal u) (m.plane u i)=0 := by
  rw [normal,map_smul,LinearMap.smul_apply,m.orthogonal_plane,smul_zero]

theorem subtract_plane (h : 0<delta u) :
    m.total-m.normal u=(-8/delta u) • ∑ i,u i • m.plane u i := by
  have b : (∑ i,u i • m.plane u i)=m.base u+(u ⬝ᵥ u) • m.total := by
    simp only [base,plane,smul_add,smul_smul,Finset.sum_add_distrib,dotProduct,Finset.sum_smul]
  rw [b,normal,orthogonal,smul_add,smul_add,smul_smul,smul_smul]
  have p : (delta u)⁻¹*8= -(-8/delta u) := by ring
  have q : -8/delta u*(u ⬝ᵥ u)=1-(delta u)⁻¹ := by
    field_simp
    <;> unfold delta
    <;> ring
  rw [p,q]
  module

theorem exact_test (h : 0<delta u) (c : ℝ) :
    c • m.total - ∑ j, (m.Q (c • m.total) (m.plane u j)) • m.e j =
      (c*delta u) • m.normal u := by
  rw [m.period_test,normal,smul_smul,mul_assoc,mul_inv_cancel₀ h.ne',mul_one]
end Marking

end Ricci5.PeriodMoments.KummerGraph
