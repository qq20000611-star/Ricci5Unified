import Ricci5.SliceAlgebra
import Mathlib.Analysis.Matrix.Order

/-! A coordinate-invariant component estimate for exactly the tensor norm
used in the flow: twice the absolute sectional curvature is at most |Rm|. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric

def tensorPower {d : ℕ} (n : ℕ) (A : CoordinateMatrix d) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℝ := fun I J => ∏ k, A (I k) (J k)

theorem tensorPower_mul {d : ℕ} (n : ℕ) (A B : CoordinateMatrix d) :
    tensorPower n (A*B) = tensorPower n A * tensorPower n B := by
  ext I J
  simp only [tensorPower, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tensorPower_one (n d : ℕ) : tensorPower n (1 : CoordinateMatrix d) = 1 := by
  ext I J
  simp only [tensorPower, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

open scoped MatrixOrder in
private theorem factor_psd {s : Type*} [Fintype s] {M : Matrix s s ℝ} (hm : M.PosSemidef) :
    ∃ S : Matrix s s ℝ, M = Sᴴ*S := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg

private theorem tensorPower_psd {d : ℕ} (n : ℕ) {A : CoordinateMatrix d} (ha : A.PosSemidef) :
    (tensorPower n A).PosSemidef := by
  obtain ⟨B, rfl⟩ := factor_psd ha
  rw [tensorPower_mul]
  have ht : tensorPower n Bᴴ = (tensorPower n B)ᴴ := by
    ext
    simp [tensorPower]
  rw [ht]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem weighted_cs {s : Type*} [Fintype s] [DecidableEq s] {M : Matrix s s ℝ} (hm : M.PosSemidef)
    (a b : s → ℝ) : (a ⬝ᵥ (M *ᵥ b))^2 ≤ (a ⬝ᵥ (M *ᵥ a)) * (b ⬝ᵥ (M *ᵥ b)) := by
  obtain ⟨S, rfl⟩ := factor_psd hm
  have ht : Sᴴ = Sᵀ := by ext; simp
  have he (u v : s → ℝ) : u ⬝ᵥ ((Sᴴ*S) *ᵥ v) = (S *ᵥ u) ⬝ᵥ (S *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ht, vecMul_transpose]
  simp only [he]
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S *ᵥ a) (S *ᵥ b)

set_option maxRecDepth 4096 in
/-- Contraction of an arbitrary covariant tensor with a contravariant test. -/
private theorem contraction_sq_le (n : ℕ) {G : MetricMatrix} (hg : G.PosDef)
    (a w : (Fin n → Index5) → ℝ) :
    (a ⬝ᵥ w)^2 ≤ (covariantNorm n G a)^2 * (w ⬝ᵥ (tensorPower n G *ᵥ w)) := by
  let P := tensorPower n G
  let Q := tensorPower n G⁻¹
  have hQ := tensorPower_psd n hg.inv.posSemidef
  have hinv : Q*P = 1 := by
    calc
      Q*P = tensorPower n (G⁻¹*G) := (tensorPower_mul n G⁻¹ G).symm
      _ = tensorPower n 1 := congrArg (tensorPower n) (G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hg.det_pos.ne'))
      _ = 1 := tensorPower_one n 5
  have hn : 0 ≤ a ⬝ᵥ (Q *ᵥ a) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg a
  have hnorm : (covariantNorm n G a)^2 = a ⬝ᵥ (Q *ᵥ a) := by
    unfold covariantNorm
    have hh : (∑ I, ∑ J, (∏ k, G⁻¹ (I k) (J k))*a I*a J) = a ⬝ᵥ (Q *ᵥ a) := by
      simp only [Q, dotProduct, Matrix.mulVec, tensorPower, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      ring
    rw [hh, Real.sq_sqrt hn]
  have hw := weighted_cs hQ a (P *ᵥ w)
  change (a ⬝ᵥ (Q *ᵥ P *ᵥ w))^2 ≤ (a ⬝ᵥ (Q *ᵥ a)) * ((P *ᵥ w) ⬝ᵥ (Q *ᵥ P *ᵥ w)) at hw
  rw [Matrix.mulVec_mulVec, hinv, one_mulVec, dotProduct_comm (P *ᵥ w) w] at hw
  rwa [hnorm]

private def planeTest (i j : Index5) : (Fin 4 → Index5) → ℝ :=
  Pi.single ![i,j,i,j] 1 - Pi.single ![j,i,i,j] 1 -
    Pi.single ![i,j,j,i] 1 + Pi.single ![j,i,j,i] 1

private theorem planeTest_norm {G : MetricMatrix} (hg : G.PosDef) (i j : Index5) :
    planeTest i j ⬝ᵥ (tensorPower 4 G *ᵥ planeTest i j) = 4 * (planeGram G i j)^2 := by
  simp only [planeTest, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    add_dotProduct, sub_dotProduct, single_one_dotProduct, Pi.add_apply, Pi.sub_apply,
    Matrix.col_apply, tensorPower, Fin.prod_univ_four]
  simp [planeGram, real_metric_symm hg j i]
  ring

theorem twice_abs_sectional_le_riemannNorm {g : Space5 → MetricMatrix} {x : Space5}
    (h : RegularAt g x) {i j : Index5} (hij : i ≠ j) :
    2 * |coordinateSectional g x i j| ≤ riemannNorm g x := by
  let A := fun I : Fin 4 → Index5 => lowered g x (I 0) (I 1) (I 2) (I 3)
  have hpair : A ⬝ᵥ planeTest i j = 4 * lowered g x i j i j := by
    simp [planeTest, dotProduct_add, dotProduct_sub, A]
    rw [lowered_skew_first h j i i j, lowered_skew_last h i j j i, lowered_skew_first h j i j i,
      lowered_skew_last h i j j i]
    ring
  have hd := planeGram_pos h.at_point hij
  have hcs := contraction_sq_le 4 h.at_point A (planeTest i j)
  rw [hpair, planeTest_norm h.at_point] at hcs
  change (4*lowered g x i j i j)^2 ≤ (riemannNorm g x)^2*(4*planeGram (g x) i j ^ 2) at hcs
  have hnon : 0 ≤ riemannNorm g x := Real.sqrt_nonneg _
  change 2*|lowered g x i j i j/planeGram (g x) i j| ≤ _
  rw [abs_div, abs_of_pos hd, ← mul_div_assoc, div_le_iff₀ hd]
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hnon hd.le)).mp
  calc
    (2*|lowered g x i j i j|)^2 = (4*lowered g x i j i j)^2/4 := by rw [mul_pow, sq_abs]; ring
    _ ≤ (riemannNorm g x)^2*(4*planeGram (g x) i j ^ 2)/4 := by gcongr
    _ = _ := by ring

theorem abs_sectional_le_riemannNorm {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x)
    {i j : Index5} (hij : i ≠ j) : |coordinateSectional g x i j| ≤ riemannNorm g x := by
  linarith [twice_abs_sectional_le_riemannNorm h hij, abs_nonneg (coordinateSectional g x i j)]

end Ricci5.LocalMetric
