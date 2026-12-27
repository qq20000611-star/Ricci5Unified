import Ricci5.KummerB3Graph

/-!
# The quadratic correction for arbitrary graph coordinates

All negative directions are retained. With u_ij = Q(k_j,p_i) the result
is −2 v uᵀ (1−u uᵀ)⁻¹ v, so only the 3 by 3 positive Gram matrix
has to be inverted on a hyperkähler four-manifold.
-/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}

def gram (u : Matrix I J ℝ) : Matrix I I ℝ := 1 - u*uᵀ
def correction (u v : Matrix I J ℝ) : Matrix I J ℝ :=
  (-2:ℝ) • (v*uᵀ*(gram u)⁻¹*v)

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
def probe (L : End H) (e : I → H) (k : J → H) : Matrix I J ℝ :=
  .of fun i j => (-1/2:ℝ)*⟪L (e i),k j⟫

variable {K : Type*} {u v : Matrix I J ℝ} {A : I → H} {B : J → H} {L : End H}

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem probe_left (f : K → H) :
    probe L (row e k u) f = probe L e f - u*probe L k f := by
  ext i l
  simp only [probe,of_apply,row,map_sub,map_sum,map_smul,inner_sub_left,sum_inner,
    real_inner_smul_left,Matrix.sub_apply,mul_apply,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem probe_right (f : K → H) :
    probe L f (row e k u) = probe L f e - probe L f k*uᵀ := by
  ext l i
  simp only [probe,of_apply,row,inner_sub_right,inner_sum,real_inner_smul_right,
    Matrix.sub_apply,mul_apply,transpose_apply,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq J] in
theorem probe_equations (ha : A = row e k u) (hb : B = row k e uᵀ)
    (pp : probe L A A = 0) (mm : probe L B B = 0) :
    gram u * probe L e B = probe L A B ∧
    probe L A e * gram u = probe L A B * uᵀ := by
  have kk : probe L k B = uᵀ * probe L e B := by
    have h : probe L (row k e uᵀ) B = 0 := by rw [← hb,mm]
    rwa [probe_left, sub_eq_zero] at h
  have ee : probe L A e = probe L A k * uᵀ := by
    have h : probe L A (row e k u) = 0 := by rw [← ha,pp]
    rwa [probe_right,sub_eq_zero] at h
  constructor
  · conv_rhs => rw [ha,probe_left,kk]
    rw [gram,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  · conv_rhs => rw [hb,probe_right,transpose_transpose]
    rw [gram,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← ee,Matrix.mul_assoc]

omit [DecidableEq J] in
theorem reduced (h : IsUnit (gram u).det)
    (ha : A = row e k u) (hb : B = row k e uᵀ)
    (pp : probe L A A = 0) (mm : probe L B B = 0) (hv : probe L A B = v) :
    -(v * probe L k B + probe L A e * v) = correction u v := by
  obtain ⟨r,s⟩ := probe_equations ha hb pp mm
  rw [hv] at r s
  have a : probe L e B = (gram u)⁻¹*v := by
    rw [← r,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.one_mul]
  have b : probe L A e = v*uᵀ*(gram u)⁻¹ := by
    rw [← s,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.mul_one]
  have k' : probe L k B = uᵀ * probe L e B := by
    have q : probe L (row k e uᵀ) B = 0 := by rw [← hb,mm]
    rwa [probe_left,sub_eq_zero] at q
  rw [k',a,b,correction]
  simp only [Matrix.mul_assoc]
  module

def speed (k : J → H) (v : Matrix I J ℝ) (i : I) := -∑ j, v i j • k j

omit [DecidableEq I] [DecidableEq J] in
theorem hessian_slots (adj : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (i : I) (j : J) :
    quadratic L (A i) (B j) (speed k v i) (speed e vᵀ j) =
      (-(v * probe L k B + probe L A e * v)) i j := by
  rw [quadratic,← adj]
  simp only [speed,map_neg,map_sum,map_smul,inner_neg_left,inner_neg_right,sum_inner,
    inner_sum,real_inner_smul_left,real_inner_smul_right,Matrix.neg_apply,Matrix.add_apply,
    mul_apply,probe,of_apply,transpose_apply]
  simp only [mul_add,mul_neg,Finset.mul_sum,neg_add]
  congr 2 <;> apply Finset.sum_congr rfl <;> intros <;> ring

omit [DecidableEq J] in
theorem hessian_graph (h : IsUnit (gram u).det) (adj : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (ha : A = row e k u) (hb : B = row k e uᵀ)
    (pp : probe L A A = 0) (mm : probe L B B = 0) (hv : probe L A B = v)
    (i : I) (j : J) :
    quadratic L (A i) (B j) (speed k v i) (speed e vᵀ j) = correction u v i j := by
  rw [hessian_slots adj,reduced h ha hb pp mm hv]

end Ricci5.Kummer.Projection.Graph
