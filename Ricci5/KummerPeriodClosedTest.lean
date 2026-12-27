import Ricci5.KummerPeriodCurrent

/-! In the negative quaternion sector, closedness implies
coclosedness, also at the differentiated level. This gives the
harmonic equation used in the Green identity without adding it
as an independent input. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

theorem closed_coclosed {D : Fin 4 → Mat4} (c : closed D)
    (q : ∀ i, ∃ v, D i=quaternionMatrix v) (j : Fin 4) :
    ∑ k, D k k j=0 := by
  choose w hw using q
  have c0 := c 1 3 2
  have c1 := c 0 3 2
  have c2 := c 0 3 1
  have c3 := c 0 2 1
  simp [hw,quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] at c0 c1 c2 c3
  fin_cases j <;> simp [hw,Fin.sum_univ_four,quaternionMatrix,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> linarith

theorem closed_harmonic {F : Curv} (c : ∀ i, closed (F i))
    (q : ∀ i j, ∃ v, F i j=quaternionMatrix v) : exteriorLap F=0 := by
  ext i j
  have skew (x y : Fin 4) : (F x y)ᵀ= -F x y := by
    obtain ⟨v,h⟩ := q x y
    rw [h]
    exact (negative_quaternion v).1
  have zero (k : Fin 4) : F k k i j+F k i j k+F k j k i=0 := by
    rw [skew_entry (skew k i) k j,skew_entry (skew k j) i k,c k k j i]
    ring
  simp only [exteriorLap,zero,sub_zero,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    closed_coclosed (c i) (q i) j,closed_coclosed (c j) (q j) i,neg_zero,add_zero,
    Matrix.zero_apply]

structure PeriodTest (R : Curv) where
  a : Fin 3 → ℝ
  b : Fin 3 → ℝ
  D : Fin 4 → Mat4
  F : Curv
  dneg : ∀ i, NegativeForm (D i)
  ddneg : ∀ i j, ∃ v, F i j = quaternionMatrix v
  cl : closed D
  dcl : ∀ i, closed (F i)
  commute : ∀ i j, R i j*rightQuaternion a=rightQuaternion a*R i j
  commutator : covariant R (quaternionMatrix b) F

namespace PeriodTest

variable {R : Curv} (T : PeriodTest R)

def field : NormalData where
  val := J (rightQuaternion T.a) (quaternionMatrix T.b)
  d i := J (rightQuaternion T.a) (T.D i)
  dd i j := J (rightQuaternion T.a) (T.F i j)

theorem properties (r : FlatRicci R) :
    T.field.valᵀ=T.field.val ∧ trace T.field.val=0 ∧
      T.field.divergence=0 ∧ T.field.operator R=0 := by
  obtain ⟨s,t,d⟩ := TT T.a T.b T.dneg T.cl
  refine ⟨s,t,d,?_⟩
  have z (i j) : (T.F i j)ᵀ= -T.F i j := by
    obtain ⟨v,h⟩ := T.ddneg i j
    rw [h]
    exact (negative_quaternion v).1
  exact harmonic_test_kernel r T.commutator (negative_quaternion T.b).1 z T.commute
    (closed_harmonic T.dcl T.ddneg)

theorem cancellation (r : FlatRicci R) (H : NormalData) (c : covariant R H.val H.dd)
    (h : H.valᵀ=H.val) (a : ∀ i j, (H.dd i j)ᵀ=H.dd i j) :
    tensorPair (twiceRicci H.dd) T.field.val=trace (H.dCurrent T.field) := by
  obtain ⟨s,_,d,k⟩ := T.properties r
  exact NormalData.paired_ricci r H T.field c h a s d k

end PeriodTest

end Ricci5.PeriodMoments.PeriodForm
