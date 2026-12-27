import Ricci5.KummerPeriodHessian
import Ricci5.KummerPeriodGraph

/-! The diagonal marked family has an explicit period Hessian.
A i are the positive representatives of the graph basis. k is
the representative of the total exceptional class. In the graph,
the negative test is c times δ k + 8 ∑ uⱼ Aⱼ. -/
noncomputable section
open Matrix Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic.Diagonal
open Ricci5.PeriodMoments.KummerGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def combination (A : Fin 3 → H) (v : Coeff) := ∑ j, v j • A j

def negative (A : Fin 3 → H) (k : H) (u : Coeff) (c : ℝ) :=
  c • (delta u • k + (8:ℝ) • combination A u)

def velocity (A : Fin 3 → H) (k : H) (u v : Coeff) (c : ℝ) :=
  (8*c) • (combination A v - (u ⬝ᵥ v) • k)

theorem left_combo (A : Fin 3 → H) (v : Coeff) (z : H) :
    ⟪combination A v,z⟫=∑ j, v j * ⟪A j,z⟫ := by
  simp only [combination,Fin.sum_univ_three,inner_add_left,real_inner_smul_left]

theorem right_combo (z : H) (A : Fin 3 → H) (v : Coeff) :
    ⟪z,combination A v⟫=∑ j, v j * ⟪z,A j⟫ := by
  simp only [combination,Fin.sum_univ_three,inner_add_right,real_inner_smul_right]

variable {L : End H} {A : Fin 3 → H} {k B : H} {u v : Coeff} {c : ℝ}

theorem negative_eq (hc : c≠0) (e : B=negative A k u c)
    (n : ⟪B,L B⟫=0) (d : ∀ j, ⟪A j,L B⟫=16*c*v j) :
    delta u * ⟪k,L B⟫= -128*c*(u ⬝ᵥ v) := by
  have h : ⟪negative A k u c,L B⟫=0 := by rw [← e,n]
  rw [negative,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,left_combo] at h
  have z := (mul_eq_zero.mp h).resolve_left hc
  simp only [d,Fin.sum_univ_three] at z
  rw [dotProduct,Fin.sum_univ_three]
  linear_combination z

theorem positive_eq (e : B=negative A k u c)
    (p : ∀ i j, ⟪L (A i),A j⟫=0) (d : ∀ j, ⟪L (A j),B⟫=16*c*v j) (i) :
    c*delta u*⟪L (A i),k⟫=16*c*v i := by
  have h := d i
  rw [e,negative,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,right_combo] at h
  simp only [p,mul_zero,Finset.sum_const_zero,add_zero] at h
  rwa [mul_assoc]

theorem formula (hc : c≠0) (hu : 0<delta u) (e : B=negative A k u c)
    (p : ∀ i j, ⟪L (A i),A j⟫=0) (n : ⟪B,L B⟫=0)
    (adj : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫)
    (d : ∀ j, (-1/2:ℝ)*⟪L (A j),B⟫= -8*c*v j) (i) :
    quadratic L (A i) B (v i • k) (velocity A k u v c)=
      128*c*(u ⬝ᵥ v)*v i/delta u := by
  have h (j) : ⟪L (A j),B⟫=16*c*v j := by linarith only [d j]
  have w := negative_eq (L:=L) (v:=v) hc e n (fun j => by rw [← adj,h])
  have z := positive_eq e p h i
  rw [quadratic,velocity,real_inner_smul_left,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,right_combo,eq_div_iff hu.ne']
  simp only [p,mul_zero,Finset.sum_const_zero,zero_sub]
  linear_combination (-v i/2)*w + 4*(u ⬝ᵥ v)*z

end Ricci5.PeriodMoments.Harmonic.Diagonal
