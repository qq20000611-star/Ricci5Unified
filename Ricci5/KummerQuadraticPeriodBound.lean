import Ricci5.KummerDiagonalHessian
import Ricci5.KummerPeriodBounds

/-! Explicit bounds for the corrected Hessian on the small
diagonal graph chart. Two point differences keep the scale of
the derivative separate from variation of the phase graph. -/
noncomputable section
open Matrix Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic.Diagonal
open Ricci5.PeriodMoments.KummerGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def correction (c : ℝ) (u v : Coeff) (i : Fin 3) := 128*c*(u ⬝ᵥ v)*v i/delta u
variable {u v z w : Coeff} {M d e : ℝ}

theorem dot_bound (a : Small u) (b : ∀ i, |v i|≤M) : |u ⬝ᵥ v|≤3*M/8 := by
  have h (j) : |u j*v j|≤1/8*M := by
    rw [abs_mul]
    exact mul_le_mul (a j) (b j) (abs_nonneg _) (by norm_num)
  rw [dotProduct,Fin.sum_univ_three]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))).trans_eq (by ring)

theorem correction_bound (a : Small u) (b : ∀ j, |v j|≤M) (c : ℝ) (i) :
    |correction c u v i|≤96*|c| *M^2 := by
  have m := (abs_nonneg _).trans (b i)
  rw [correction,abs_div,abs_of_pos a.pos,div_le_iff₀ a.pos,abs_mul,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<128)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (dot_bound a b) (by positivity)) (b i)
    (abs_nonneg _) (by positivity)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left a.delta_bounds.1 (by positivity)))

theorem dot_change (a : Small z) (b : ∀ i, |v i|≤M)
    (p : Change u z d) (q : Change v w e) :
    |u ⬝ᵥ v-z ⬝ᵥ w|≤3*(d*M+e/8) := by
  have hd := (abs_nonneg _).trans (p 0)
  have h (i) : |u i*v i-z i*w i|≤d*M+e/8 := by
    rw [show u i*v i-z i*w i=(u i-z i)*v i+z i*(v i-w i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (p i) (b i) (abs_nonneg _) hd)
      (mul_le_mul (a i) (q i) (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  rw [dotProduct,dotProduct,← Finset.sum_sub_distrib,Fin.sum_univ_three]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))).trans_eq (by ring)

theorem correction_diff (a : Small u) (f : Small z)
    (b : ∀ i, |v i|≤M) (g : ∀ i, |w i|≤M)
    (p : Change u z d) (q : Change v w e) (c : ℝ) (i) :
    |correction c u v i-correction c z w i| ≤
      |c| * (1920*d*M^2+192*M*e) := by
  have hd := (abs_nonneg _).trans (p i)
  have he := (abs_nonneg _).trans (q i)
  have hm := (abs_nonneg _).trans (b i)
  have t : |(u ⬝ᵥ v)*v i-(z ⬝ᵥ w)*w i|≤3*(d*M+e/8)*M+(3*M/8)*e := by
    rw [show (u ⬝ᵥ v)*v i-(z ⬝ᵥ w)*w i=
      (u ⬝ᵥ v-z ⬝ᵥ w)*v i+(z ⬝ᵥ w)*(v i-w i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (dot_change f b p q) (b i) (abs_nonneg _) (by positivity))
      (mul_le_mul (dot_bound f g) (q i) (abs_nonneg _) (by positivity))
  have x : correction c u v i * delta u=128*c*(u ⬝ᵥ v)*v i :=
    div_mul_cancel₀ _ a.pos.ne'
  have y : correction c z w i * delta z=128*c*(z ⬝ᵥ w)*w i :=
    div_mul_cancel₀ _ f.pos.ne'
  have step : (correction c u v i-correction c z w i)*delta u=
      128*c*((u ⬝ᵥ v)*v i-(z ⬝ᵥ w)*w i) +
        correction c z w i*(delta z-delta u) := by
    linear_combination x-y
  apply le_of_mul_le_mul_right _ a.pos
  rw [← abs_of_pos a.pos,← abs_mul,step,abs_of_pos a.pos]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<128),abs_sub_comm (delta z)]
  refine (add_le_add (mul_le_mul_of_nonneg_left t (by positivity : 0≤128*|c|))
    (mul_le_mul (correction_bound f g c i) (p.delta_diff a f) (abs_nonneg _) (by positivity))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left a.delta_bounds.1 (by positivity))
  exact le_of_eq (by ring)

end Ricci5.PeriodMoments.Harmonic.Diagonal
