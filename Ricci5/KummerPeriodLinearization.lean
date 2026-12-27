import Ricci5.KummerPeriodWeitzenbock

/-! Linearization of the Ricci contraction in normal coordinates.
The starting expression is the contraction of the covariant
derivative of twice the connection variation. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

variable {R F : Curv} {H : Mat4}

def dGamma (F : Curv) (p i j k : Fin 4) :=
  F p i j k + F p j i k - F p k i j

def twiceRicci (F : Curv) : Mat4 :=
  fun i j => ∑ k, (dGamma F k i j k - dGamma F j i k k)

def dBianchi (F : Curv) : Mat4 :=
  fun i j => ∑ k, (F i k k j - F i j k k/2)

def lie (W : Mat4) := W + Wᵀ

theorem trace_commutes (r : FlatRicci R) (c : covariant R H F)
    (h : Hᵀ=H) (i j : Fin 4) : ∑ k, F i j k k=∑ k, F j i k k := by
  have e (p k : Fin 4) : H k p=H p k := congrFun (congrFun h p) k
  have z : (∑ k, ∑ p, R p k i j * H p k)=0 := by
    apply eq_zero_of_neg_eq
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by
      rw [r.skew k p i j,e p k,neg_mul,neg_neg]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun k _ => c i j k k]
  have y : (∑ k, ∑ p, R p k i j * H k p)=0 := by
    exact Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by rw [e p k]) z
  rw [Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib,z,y,add_zero,neg_zero]

theorem ricci_expand (r : FlatRicci R) (c : covariant R H F)
    (h : Hᵀ=H) (a : ∀ i j, (F i j)ᵀ=F i j) :
    twiceRicci F= -(∑ i, F i i) + mixed F + (mixed F)ᵀ + lie (dBianchi F) := by
  ext i j
  have e (p q k l : Fin 4) : F p q l k=F p q k l :=
    congrFun (congrFun (a p q) k) l
  have y (k : Fin 4) :
      dGamma F k i j k - dGamma F j i k k =
        F k i k j + F k j k i - F k k i j - F j i k k := by
    rw [dGamma,dGamma,e k i k j,e k j k i]
    ring
  simp only [twiceRicci,y,lie,dBianchi,mixed,Matrix.add_apply,Matrix.neg_apply,
    transpose_apply,Matrix.sum_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,trace_commutes r c h i j]
  ring

theorem ricci_variation (r : FlatRicci R) (c : covariant R H F)
    (h : Hᵀ=H) (a : ∀ i j, (F i j)ᵀ=F i j) :
    twiceRicci F= lap R H (fun i => F i i) + lie (dBianchi F) := by
  rw [ricci_expand r c h a,mixed_eq r c,transpose_neg,transpose_curvature r.sym,h,lap,two_smul]
  abel

theorem in_kernel (r : FlatRicci R) (c : covariant R H F)
    (h : Hᵀ=H) (a : ∀ i j, (F i j)ᵀ=F i j)
    (fam : twiceRicci F=0) (gauge : dBianchi F=0) :
    lap R H (fun i => F i i)=0 := by
  rwa [ricci_variation r c h a,gauge,lie,transpose_zero,add_zero,add_zero] at fam

end Ricci5.PeriodMoments.PeriodForm
