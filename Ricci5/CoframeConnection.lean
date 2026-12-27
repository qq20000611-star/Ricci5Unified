import Ricci5.FirstKind

/-! Identification of a skew torsion-free coframe connection with the
Christoffel symbols computed from the coordinate metric. -/
noncomputable section
open Filter Matrix Topology
namespace Ricci5.LocalMetric
variable {d : ℕ}
local notation "S" => CoordinateSpace d
local notation "Mat" => CoordinateMatrix d

private theorem skew_pair (W : Mat) (skew : ∀ a b, W a b= -W b a) (u v : S) :
    (∑ a, (∑ b, W a b*u b)*v a)= -(∑ a, u a*(∑ b,W a b*v b)) := by
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [skew b a]; ring

/-- The metric derivative in an orthonormal frame determines its connection
when the coframe structure equations have zero torsion. -/
theorem christoffel_of_coframe
    {g E : S → Mat} {x : S} (gram : ∀ᶠ y in 𝓝 x, g y=(E y).transpose*E y)
    (det : IsUnit (g x).det) (sm : ∀ a j, DifferentiableAt ℝ (fun y => E y a j) x)
    (W : Fin d → Mat) (skew : ∀ i a b, W i a b= -W i b a)
    (torsion : ∀ a i j, partialDeriv (fun y => E y a j) i x-partialDeriv (fun y => E y a i) j x+
      ∑ b,(W i a b*E x b j-W j a b*E x b i)=0) (a i j : Fin d) :
    ∑ k,E x a k*christoffel g x k i j=
      partialDeriv (fun y => E y a j) i x+∑ b,W i a b*E x b j := by
  let B (i j a : Fin d) := partialDeriv (fun y => E y a j) i x+∑ b,W i a b*E x b j
  have sy (i j : Fin d) : B i j=B j i := by
    funext a
    have t := torsion a i j
    rw [Finset.sum_sub_distrib] at t
    unfold B
    linarith
  let L (i j l : Fin d) := ∑ b, E x b l*B i j b
  have deriv (i j l : Fin d) : partialDeriv (fun y => g y j l) i x=L i j l+L i l j := by
    have germ : (fun y => g y j l)=ᶠ[𝓝 x] (fun y => ∑ b,E y b j*E y b l) := by
      filter_upwards [gram] with y hy
      rw [hy,Matrix.mul_apply]; rfl
    rw [partial_germ_eq germ,partial_sum_at (f:=fun b y => E y b j*E y b l) (fun b => (sm b j).mul (sm b l))]
    simp_rw [partial_mul_at (sm _ _) (sm _ _)]
    have cancel := skew_pair (W i) (skew i) (fun b => E x b j) (fun b => E x b l)
    simp only [L,B,mul_add,Finset.sum_add_distrib]
    have comm (f h : Fin d → ℝ) : (∑ b,f b*h b)=∑ b,h b*f b := Finset.sum_congr rfl (fun b _ => mul_comm _ _)
    rw [comm (fun b => E x b l) (fun b => ∑ b',W i b b'*E x b' j)]
    rw [cancel,comm (fun b => partialDeriv (fun y => E y b j) i x) (fun b => E x b l)]
    ring
  have fk : (fun l => firstKind g x l i j)=(E x).transpose *ᵥ B i j := by
    funext l
    change _=L i j l
    have swap (u v l : Fin d) : L u v l=L v u l := by simp only [L,sy u v]
    unfold firstKind
    rw [deriv,deriv,deriv,swap j i l,swap l i j,swap l j i]
    ring
  have be : ((g x)⁻¹*(E x).transpose)*E x=1 := by
    rw [Matrix.mul_assoc,←gram.self_of_nhds,Matrix.nonsing_inv_mul _ det]
  have eb : E x*((g x)⁻¹*(E x).transpose)=1 := mul_eq_one_comm.mp be
  change (E x *ᵥ (fun k => christoffel g x k i j)) a=B i j a
  rw [gamma_vec,fk,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,eb,Matrix.one_mulVec]

end Ricci5.LocalMetric
