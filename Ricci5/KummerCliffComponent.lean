import Ricci5.KummerCliffPlane

/-! # Pointwise coordinate components controlled by the metric norm on curvature -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open scoped Matrix
variable {z r : ℝ} {g h : MetricField} {x : Space5}
  {F : Space5 → Space5} {A B : Space4 → Mat4}

open Matrix

open scoped MatrixOrder in
private theorem square_factor {G : MetricMatrix} (h : G.PosDef) :
    ∃ S, G⁻¹ = Sᵀ * S := by
  obtain ⟨S,a⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.inv.posSemidef.nonneg
  refine ⟨S,?_⟩
  change G⁻¹ = Sᴴ * S at a
  simpa using a

set_option maxRecDepth 4096 in
theorem component {G : MetricMatrix} (h : G.PosDef) (n : ℕ)
    (u : (Fin n → Index5) → ℝ) (i : Fin n → Index5) :
    u i ^ 2 ≤ covariantNorm n G u ^ 2 * ∏ k, G (i k) (i k) := by
  obtain ⟨S,e⟩ := square_factor h
  let P := tensorPower n G
  let Q := tensorPower n G⁻¹
  let T := tensorPower n S
  have d : Q = Tᵀ*T := by simp only [Q,e,tensorPower_mul,tensorPower_transpose,T]
  have f (a b : (Fin n → Index5) → ℝ) : (T *ᵥ a) ⬝ᵥ (T *ᵥ b) = a ⬝ᵥ (Q *ᵥ b) := by
    rw [d,←Matrix.mulVec_mulVec,dotProduct_mulVec a,vecMul_transpose]
  have p : Q * P = 1 := by
    unfold Q P
    rw [← tensorPower_mul,G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.det_pos.ne')]
    ext k j
    simp only [tensorPower, Matrix.one_apply,Fintype.prod_boole,funext_iff]
    split_ifs <;> rfl
  have s : covariantNorm n G u ^ 2 = u ⬝ᵥ (Q *ᵥ u) := by
    have b : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by
      rw [←f]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [covariantNorm,show (∑ I, ∑ J, (∏ k, G⁻¹ (I k) (J k))*u I*u J) =
      u ⬝ᵥ (Q *ᵥ u) by
        simp only [Q,dotProduct,mulVec,tensorPower,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      Real.sq_sqrt b]
  let v := P *ᵥ Pi.single i 1
  have a : ((T *ᵥ u) ⬝ᵥ (T *ᵥ v))^2 ≤
      ((T *ᵥ u) ⬝ᵥ (T *ᵥ u)) * ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) := by
    simpa only [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T *ᵥ u) (T *ᵥ v)
  rw [s]
  rw [f,f,f] at a
  simp only [v,Matrix.mulVec_mulVec,p,one_mulVec,dotProduct_single_one] at a
  simp only [Matrix.mulVec_single_one,Matrix.col_apply] at a
  exact a

theorem curvature_component (h : RegularAt g x) (i j k l : Index5) :
    lowered g x i j k l ^ 2 ≤ riemannNorm g x ^ 2 *
      (g x i i * g x j j * g x k k * g x l l) := by
  let u := fun I : Fin 4 → Index5 => lowered g x (I 0) (I 1) (I 2) (I 3)
  have c := component h.at_point 4 u ![i,j,k,l]
  rw [Fin.prod_univ_four] at c
  exact c

end Ricci5.Cliff
